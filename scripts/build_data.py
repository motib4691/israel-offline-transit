#!/usr/bin/env python3
"""
Build a compact, high-speed offline Israeli public-transport SQLite database (format v7).

1. Filters active schedules only (yesterday to +35 days).
2. Preserves all fields required by the app (stop_desc, platform_code, parent_station,
   route_desc, route_type, stable GTFS stop_id/stop_code, exact per-trip times down
   to the second including dwell times and overnight trips >= 24:00).
3. Replaces raw stop_times / trip_patterns with deduplicated timing_profiles and
   compressed per-pattern schedule BLOBs, eliminating multi-hundred-MB text/index bloat.
4. Prunes inactive routes/stops while preserving active parent_station records.
5. Adds simplified road shapes (pattern_shapes + shape_geoms), pickup/drop-off flags
   per pattern stop, authoritative line/direction/alternative metadata, and fare_tiers.
"""

import argparse
import csv
import io
import math
import os
import re
import sqlite3
import sys
import tempfile
import zipfile
import zlib
from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path


REQUIRED_GTFS_FILES = (
    "agency.txt",
    "routes.txt",
    "trips.txt",
    "stops.txt",
    "stop_times.txt",
    "calendar.txt",
)

WEEKDAY_COLUMNS = (
    "monday",
    "tuesday",
    "wednesday",
    "thursday",
    "friday",
    "saturday",
    "sunday",
)

CITY_DESC_REGEX = re.compile(
    r"עיר:\s*([^\n\r]+?)(?=\s+(?:רציף|קומה|רחוב|שכונה|אזור):|$)"
)

DEFAULT_BUS_FARES = (
    (15.0, 8.00, 90),
    (40.0, 14.50, 0),
    (120.0, 19.00, 0),
    (225.0, 32.50, 0),
    (99999.0, 74.00, 0),
)

DEFAULT_RAIL_FARES = (
    (15.0, 11.50, 0),
    (40.0, 21.00, 0),
    (75.0, 27.00, 0),
    (120.0, 30.50, 0),
    (99999.0, 52.50, 0),
)


def encode_uvarint(value: int, out: bytearray) -> None:
    v = int(value)
    if v < 0:
        raise ValueError(f"Unsigned varint cannot encode negative value: {v}")
    while v >= 0x80:
        out.append((v & 0x7F) | 0x80)
        v >>= 7
    out.append(v)


def encode_svarint(value: int, out: bytearray) -> None:
    v = int(value)
    zigzag = (v << 1) ^ (-1 if v < 0 else 0)
    encode_uvarint(zigzag, out)


def decode_uvarint(buf: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        result |= (b & 0x7F) << shift
        if b < 0x80:
            return result, pos
        shift += 7


def decode_svarint(buf: bytes, pos: int) -> tuple[int, int]:
    z, pos = decode_uvarint(buf, pos)
    val = (z >> 1) ^ (-(z & 1))
    return val, pos


def detect_encoding(archive: zipfile.ZipFile, member_name: str) -> str:
    with archive.open(member_name, "r") as raw:
        sample = raw.read(128 * 1024)
    trimmed = sample[:-4] if len(sample) > 4 else sample
    for encoding in ("utf-8-sig", "utf-8", "cp1255", "windows-1252"):
        try:
            trimmed.decode(encoding)
            return encoding
        except UnicodeDecodeError:
            continue
    return "utf-8-sig"


def open_csv_reader(archive: zipfile.ZipFile, member_name: str):
    encoding = detect_encoding(archive, member_name)
    raw_stream = archive.open(member_name, "r")
    text_stream = io.TextIOWrapper(raw_stream, encoding=encoding, errors="replace", newline="")
    reader = csv.reader(text_stream)
    return raw_stream, text_stream, reader


def normalize_headers(headers: list[str]) -> dict[str, int]:
    mapping: dict[str, int] = {}
    for idx, col in enumerate(headers):
        clean = (col or "").strip().lstrip("\ufeff").lower()
        if clean and clean not in mapping:
            mapping[clean] = idx
    return mapping


def get_col(row: list[str], col_map: dict[str, int], name: str, default: str = "") -> str:
    idx = col_map.get(name)
    if idx is None or idx >= len(row):
        return default
    val = row[idx]
    return val.strip() if val else default


def get_first_col(row: list[str], col_map: dict[str, int], names: tuple[str, ...], default: str = "") -> str:
    for name in names:
        idx = col_map.get(name)
        if idx is not None and idx < len(row):
            val = row[idx].strip()
            if val:
                return val
    return default


def parse_gtfs_time(value: str, row_number: int) -> int | None:
    if not value:
        return None
    match = re.fullmatch(r"([0-9]{1,3}):([0-5][0-9]):([0-5][0-9])", value)
    if not match:
        raise ValueError(f"Invalid GTFS time at row {row_number}: {value!r}")
    return int(match.group(1)) * 3600 + int(match.group(2)) * 60 + int(match.group(3))


def parse_nonnegative_int(value: str, field_name: str, row_number: int) -> int:
    if not re.fullmatch(r"[0-9]+", value):
        raise ValueError(f"Invalid integer in {field_name} at row {row_number}: {value!r}")
    return int(value)


def parse_optional_float(value: str) -> float | None:
    if not value:
        return None
    try:
        val = float(value)
        return val if val == val else None
    except ValueError:
        return None


def find_archive_member(archive: zipfile.ZipFile, target_name: str) -> str | None:
    target = target_name.lower()
    for name in archive.namelist():
        if not name.endswith("/") and Path(name).name.lower() == target:
            return name
    return None


def extract_city_from_stop_desc(desc: str) -> str:
    if not desc:
        return ""
    match = CITY_DESC_REGEX.search(desc)
    return match.group(1).strip() if match else ""


def _perpendicular_distance_meters(
    pt: tuple[float, float],
    line_start: tuple[float, float],
    line_end: tuple[float, float],
    cos_lat: float,
) -> float:
    lat_to_m = 111320.0
    lon_to_m = 111320.0 * cos_lat

    px = (pt[1] - line_start[1]) * lon_to_m
    py = (pt[0] - line_start[0]) * lat_to_m
    ex = (line_end[1] - line_start[1]) * lon_to_m
    ey = (line_end[0] - line_start[0]) * lat_to_m

    seg_len_sq = ex * ex + ey * ey
    if seg_len_sq <= 1e-9:
        return math.hypot(px, py)
    t = max(0.0, min(1.0, (px * ex + py * ey) / seg_len_sq))
    proj_x = t * ex
    proj_y = t * ey
    return math.hypot(px - proj_x, py - proj_y)


def simplify_shape_points(
    points: list[tuple[float, float]],
    tolerance_meters: float = 18.0,
) -> list[tuple[float, float]]:
    n = len(points)
    if n <= 2:
        return points

    cos_lat = max(0.1, math.cos(math.radians(points[0][0])))
    keep = bytearray(n)
    keep[0] = 1
    keep[n - 1] = 1

    stack: list[tuple[int, int]] = [(0, n - 1)]
    while stack:
        start_idx, end_idx = stack.pop()
        if end_idx - start_idx <= 1:
            continue
        start_pt = points[start_idx]
        end_pt = points[end_idx]
        max_dist = -1.0
        farthest_idx = -1
        for i in range(start_idx + 1, end_idx):
            d = _perpendicular_distance_meters(points[i], start_pt, end_pt, cos_lat)
            if d > max_dist:
                max_dist = d
                farthest_idx = i
        if max_dist > tolerance_meters and farthest_idx > start_idx:
            keep[farthest_idx] = 1
            stack.append((start_idx, farthest_idx))
            stack.append((farthest_idx, end_idx))

    return [points[i] for i in range(n) if keep[i]]


def encode_shape_blob(points: list[tuple[float, float]]) -> bytes:
    raw = bytearray()
    encode_uvarint(len(points), raw)
    prev_lat_i = 0
    prev_lon_i = 0
    for lat, lon in points:
        lat_i = int(round(lat * 100000.0))
        lon_i = int(round(lon * 100000.0))
        encode_svarint(lat_i - prev_lat_i, raw)
        encode_svarint(lon_i - prev_lon_i, raw)
        prev_lat_i = lat_i
        prev_lon_i = lon_i

    raw_bytes = bytes(raw)
    compressed = zlib.compress(raw_bytes, level=6)
    if len(compressed) + 1 < len(raw_bytes):
        return b"\x01" + compressed
    return b"\x00" + raw_bytes


def decode_shape_blob(blob: bytes) -> list[tuple[float, float]]:
    if not blob:
        return []
    mode = blob[0]
    payload = blob[1:]
    if mode == 1:
        payload = zlib.decompress(payload)
    elif mode != 0:
        raise ValueError(f"Unknown shape encoding mode: {mode}")

    count, pos = decode_uvarint(payload, 0)
    points: list[tuple[float, float]] = []
    cur_lat = 0
    cur_lon = 0
    for _ in range(count):
        dlat, pos = decode_svarint(payload, pos)
        dlon, pos = decode_svarint(payload, pos)
        cur_lat += dlat
        cur_lon += dlon
        points.append((cur_lat / 100000.0, cur_lon / 100000.0))
    return points


def load_services(
    archive: zipfile.ZipFile,
    min_date_int: int,
    max_date_int: int,
) -> tuple[dict[str, int], list[tuple[int, int, int, int]], list[tuple[int, int, int]]]:
    raw_calendars: dict[str, tuple[int, int, int]] = {}
    calendar_member = find_archive_member(archive, "calendar.txt")
    if not calendar_member:
        raise ValueError("Missing required GTFS file: calendar.txt")

    raw_s, text_s, reader = open_csv_reader(archive, calendar_member)
    try:
        headers = next(reader, [])
        col_map = normalize_headers(headers)
        for row in reader:
            if not row:
                continue
            s_id = get_col(row, col_map, "service_id")
            start_str = get_col(row, col_map, "start_date")
            end_str = get_col(row, col_map, "end_date")
            if not s_id or len(start_str) != 8 or len(end_str) != 8:
                continue
            start_int = int(start_str)
            end_int = int(end_str)
            if end_int < min_date_int or start_int > max_date_int:
                continue
            mask = 0
            for bit_idx, day_col in enumerate(WEEKDAY_COLUMNS):
                if get_col(row, col_map, day_col) == "1":
                    mask |= 1 << bit_idx
            clamped_start = max(start_int, min_date_int)
            clamped_end = min(end_int, max_date_int)
            if clamped_start <= clamped_end:
                raw_calendars[s_id] = (mask, clamped_start, clamped_end)
    finally:
        text_s.close()
        raw_s.close()

    raw_exceptions: dict[str, list[tuple[int, int]]] = defaultdict(list)
    dates_member = find_archive_member(archive, "calendar_dates.txt")
    if dates_member:
        raw_s, text_s, reader = open_csv_reader(archive, dates_member)
        try:
            headers = next(reader, [])
            col_map = normalize_headers(headers)
            for row in reader:
                if not row:
                    continue
                s_id = get_col(row, col_map, "service_id")
                date_str = get_col(row, col_map, "date")
                ex_str = get_col(row, col_map, "exception_type")
                if not s_id or len(date_str) != 8 or ex_str not in ("1", "2"):
                    continue
                date_int = int(date_str)
                if min_date_int <= date_int <= max_date_int:
                    raw_exceptions[s_id].append((date_int, int(ex_str)))
        finally:
            text_s.close()
            raw_s.close()

    candidate_service_ids = set(raw_calendars.keys())
    for s_id, ex_list in raw_exceptions.items():
        if any(ex_type == 1 for _, ex_type in ex_list):
            candidate_service_ids.add(s_id)

    signature_to_idx: dict[tuple, int] = {}
    service_id_to_idx: dict[str, int] = {}
    calendar_rows: list[tuple[int, int, int, int]] = []
    calendar_date_rows: list[tuple[int, int, int]] = []

    for s_id in sorted(candidate_service_ids):
        cal_tuple = raw_calendars.get(s_id, (0, min_date_int, max_date_int))
        mask, start_int, end_int = cal_tuple
        ex_map = {d: ex for d, ex in raw_exceptions.get(s_id, ())}
        sorted_ex = tuple(sorted(ex_map.items()))
        if mask == 0 and not any(ex == 1 for _, ex in sorted_ex):
            continue

        sig = (mask, start_int, end_int, sorted_ex)
        s_idx = signature_to_idx.get(sig)
        if s_idx is None:
            s_idx = len(signature_to_idx)
            signature_to_idx[sig] = s_idx
            calendar_rows.append((s_idx, mask, start_int, end_int))
            for d_int, ex_type in sorted_ex:
                calendar_date_rows.append((s_idx, d_int, ex_type))

        service_id_to_idx[s_id] = s_idx

    print(
        f"Active service IDs: {len(service_id_to_idx):,} "
        f"(deduplicated into {len(calendar_rows):,} unique schedules)"
    )
    return service_id_to_idx, calendar_rows, calendar_date_rows


def load_agencies(archive: zipfile.ZipFile) -> dict[str, str]:
    member = find_archive_member(archive, "agency.txt")
    if not member:
        raise ValueError("Missing required GTFS file: agency.txt")
    agencies: dict[str, str] = {}
    raw_s, text_s, reader = open_csv_reader(archive, member)
    try:
        headers = next(reader, [])
        col_map = normalize_headers(headers)
        for row in reader:
            if not row:
                continue
            a_id = get_col(row, col_map, "agency_id")
            a_name = get_col(row, col_map, "agency_name")
            if a_name or a_id:
                agencies[a_id] = a_name
    finally:
        text_s.close()
        raw_s.close()
    return agencies


def load_routes(archive: zipfile.ZipFile) -> dict[str, tuple[str, str, str, str, str]]:
    member = find_archive_member(archive, "routes.txt")
    if not member:
        raise ValueError("Missing required GTFS file: routes.txt")
    routes: dict[str, tuple[str, str, str, str, str]] = {}
    raw_s, text_s, reader = open_csv_reader(archive, member)
    try:
        headers = next(reader, [])
        col_map = normalize_headers(headers)
        for row in reader:
            if not row:
                continue
            r_id = get_col(row, col_map, "route_id")
            if not r_id:
                continue
            agency_id = get_col(row, col_map, "agency_id")
            short_name = get_col(row, col_map, "route_short_name")
            long_name = get_col(row, col_map, "route_long_name")
            route_type = get_col(row, col_map, "route_type", "3")
            route_desc = get_col(row, col_map, "route_desc")
            routes[r_id] = (agency_id, short_name, long_name, route_type, route_desc)
    finally:
        text_s.close()
        raw_s.close()
    print(f"Loaded routes: {len(routes):,}")
    return routes


def load_route_networks_metadata(
    route_networks_path: Path | None,
) -> dict[str, tuple[str, str, str]]:
    """
    Loads authoritative (office_line_id, direction_code, line_alternative)
    keyed by GTFS route_id from RouteNetworksByDate.zip or ClusterToLine.zip.
    """
    if not route_networks_path or not route_networks_path.is_file():
        return {}

    result: dict[str, tuple[str, str, str]] = {}
    try:
        with zipfile.ZipFile(route_networks_path, "r") as rn_zip:
            candidate_members = [
                name for name in rn_zip.namelist()
                if not name.endswith("/") and name.lower().endswith((".txt", ".csv"))
            ]
            if not candidate_members:
                return {}

            member = next(
                (m for m in candidate_members if "routenetwork" in m.lower() or "clustertoline" in m.lower()),
                candidate_members[0],
            )
            raw_s, text_s, reader = open_csv_reader(rn_zip, member)
            try:
                headers = next(reader, [])
                col_map = normalize_headers(headers)
                for row in reader:
                    if not row:
                        continue
                    r_id = get_first_col(row, col_map, ("route_id", "routeid", "gtfs_route_id"))
                    if not r_id:
                        continue
                    office_id = get_first_col(
                        row,
                        col_map,
                        ("officelineid", "office_line_id", "line_ref", "makat", "catalog"),
                    )
                    direction = get_first_col(
                        row,
                        col_map,
                        ("direction", "direction_id", "dir"),
                    )
                    alternative = get_first_col(
                        row,
                        col_map,
                        ("linealternative", "line_alternative", "alternative", "alt"),
                    )
                    if office_id or direction or alternative:
                        result[r_id] = (office_id, direction, alternative)
            finally:
                text_s.close()
                raw_s.close()
        print(f"Loaded authoritative route metadata entries: {len(result):,} from {route_networks_path.name}")
    except Exception as exc:
        print(f"WARNING: Failed reading {route_networks_path.name}: {exc}")

    return result


def load_fare_tiers(
    gtfs_archive: zipfile.ZipFile,
    tariff_path: Path | None,
) -> list[tuple[str, int, float, float, int]]:
    """
    Extracts concise fare tiers (<= 10 rows total) for 'bus' and 'rail'.
    Uses fare_attributes.txt from GTFS for uniform bus/light-rail distance tiers,
    and tarrif_2022.zip (if present) or official defaults as fallback.
    """
    bus_prices: list[float] = []
    fare_attr_member = find_archive_member(gtfs_archive, "fare_attributes.txt")
    if fare_attr_member:
        raw_s, text_s, reader = open_csv_reader(gtfs_archive, fare_attr_member)
        try:
            headers = next(reader, [])
            col_map = normalize_headers(headers)
            unique_prices: set[float] = set()
            for row in reader:
                if not row:
                    continue
                price_str = get_col(row, col_map, "price")
                currency = get_col(row, col_map, "currency_type", "ILS").upper()
                if currency and currency != "ILS":
                    continue
                price_val = parse_optional_float(price_str)
                if price_val is not None and 2.0 <= price_val <= 150.0:
                    unique_prices.add(round(price_val, 2))
            if len(unique_prices) >= len(DEFAULT_BUS_FARES):
                sorted_p = sorted(unique_prices)
                # Standard Israeli reform has 5 distance tiers; take exact 5 if matched
                if len(sorted_p) == len(DEFAULT_BUS_FARES):
                    bus_prices = sorted_p
                else:
                    # Keep the canonical tier prices closest to known tier structure if extra special fares exist
                    filtered = [p for p in sorted_p if p >= 5.5]
                    if len(filtered) >= len(DEFAULT_BUS_FARES):
                        bus_prices = filtered[:len(DEFAULT_BUS_FARES) - 1] + [filtered[-1]]
        except Exception as exc:
            print(f"WARNING: Could not parse fare_attributes.txt: {exc}")
        finally:
            text_s.close()
            raw_s.close()

    rail_prices: list[float] = []
    if tariff_path and tariff_path.is_file():
        try:
            with zipfile.ZipFile(tariff_path, "r") as t_zip:
                for member in t_zip.namelist():
                    if member.endswith("/") or not member.lower().endswith((".txt", ".csv")):
                        continue
                    raw_s, text_s, reader = open_csv_reader(t_zip, member)
                    try:
                        headers = next(reader, [])
                        col_map = normalize_headers(headers)
                        # Look for explicit rail/train fare rows if present in tariff archive
                        found_rail: set[float] = set()
                        for row in reader:
                            if not row:
                                continue
                            joined = " ".join(row).lower()
                            if "rail" in joined or "רכבת" in joined:
                                for col_name in ("price", "fare", "amount", "tariff", "single_price"):
                                    p_val = parse_optional_float(get_col(row, col_map, col_name))
                                    if p_val is not None and 5.0 <= p_val <= 120.0:
                                        found_rail.add(round(p_val, 2))
                        if len(found_rail) == len(DEFAULT_RAIL_FARES):
                            rail_prices = sorted(found_rail)
                            break
                    finally:
                        text_s.close()
                        raw_s.close()
        except Exception as exc:
            print(f"WARNING: Could not inspect {tariff_path.name}: {exc}")

    rows: list[tuple[str, int, float, float, int]] = []
    for idx, (max_km, def_price, transfer_mins) in enumerate(DEFAULT_BUS_FARES):
        price = bus_prices[idx] if len(bus_prices) == len(DEFAULT_BUS_FARES) else def_price
        rows.append(("bus", idx, max_km, price, transfer_mins))

    for idx, (max_km, def_price, transfer_mins) in enumerate(DEFAULT_RAIL_FARES):
        price = rail_prices[idx] if len(rail_prices) == len(DEFAULT_RAIL_FARES) else def_price
        rows.append(("rail", idx, max_km, price, transfer_mins))

    print(
        "Fare tiers prepared: "
        f"bus={[r[3] for r in rows if r[0] == 'bus']}, "
        f"rail={[r[3] for r in rows if r[0] == 'rail']}"
    )
    return rows


def load_stops(archive: zipfile.ZipFile) -> tuple[
    dict[str, int],
    list[tuple[str, str, str, float | None, float | None, str, str, str]],
]:
    member = find_archive_member(archive, "stops.txt")
    if not member:
        raise ValueError("Missing required GTFS file: stops.txt")
    stop_id_to_raw_idx: dict[str, int] = {}
    raw_stops: list[tuple[str, str, str, float | None, float | None, str, str, str]] = []

    raw_s, text_s, reader = open_csv_reader(archive, member)
    try:
        headers = next(reader, [])
        col_map = normalize_headers(headers)
        for row in reader:
            if not row:
                continue
            s_id = get_col(row, col_map, "stop_id")
            if not s_id or s_id in stop_id_to_raw_idx:
                continue
            s_code = get_col(row, col_map, "stop_code")
            s_name = get_col(row, col_map, "stop_name")
            s_lat = parse_optional_float(get_col(row, col_map, "stop_lat"))
            s_lon = parse_optional_float(get_col(row, col_map, "stop_lon"))
            parent_station = get_col(row, col_map, "parent_station")
            stop_desc = get_col(row, col_map, "stop_desc")
            platform_code = get_col(row, col_map, "platform_code")

            stop_id_to_raw_idx[s_id] = len(raw_stops)
            raw_stops.append(
                (s_id, s_code, s_name, s_lat, s_lon, parent_station, stop_desc, platform_code)
            )
    finally:
        text_s.close()
        raw_s.close()

    print(f"Loaded stops: {len(raw_stops):,}")
    return stop_id_to_raw_idx, raw_stops


def load_active_trips(
    archive: zipfile.ZipFile,
    service_id_to_idx: dict[str, int],
    raw_routes: dict[str, tuple[str, str, str, str, str]],
) -> tuple[
    dict[str, int],
    list[tuple[str, int, str, int, str]],
    list[str],
]:
    member = find_archive_member(archive, "trips.txt")
    if not member:
        raise ValueError("Missing required GTFS file: trips.txt")

    trip_id_to_idx: dict[str, int] = {}
    trip_meta: list[tuple[str, int, str, int, str]] = []
    headsign_to_idx: dict[str, int] = {"": 0}
    headsigns: list[str] = [""]

    raw_s, text_s, reader = open_csv_reader(archive, member)
    try:
        headers = next(reader, [])
        col_map = normalize_headers(headers)
        for row in reader:
            if not row:
                continue
            t_id = get_col(row, col_map, "trip_id")
            r_id = get_col(row, col_map, "route_id")
            s_id = get_col(row, col_map, "service_id")
            if not t_id or r_id not in raw_routes:
                continue
            s_idx = service_id_to_idx.get(s_id)
            if s_idx is None:
                continue

            direction_id = get_col(row, col_map, "direction_id")
            headsign = get_col(row, col_map, "trip_headsign")
            shape_id = get_col(row, col_map, "shape_id")
            h_idx = headsign_to_idx.get(headsign)
            if h_idx is None:
                h_idx = len(headsigns)
                headsign_to_idx[headsign] = h_idx
                headsigns.append(headsign)

            t_idx = len(trip_meta)
            trip_id_to_idx[t_id] = t_idx
            trip_meta.append((r_id, s_idx, direction_id, h_idx, shape_id))
    finally:
        text_s.close()
        raw_s.close()

    print(f"Active trips loaded: {len(trip_meta):,} (headsigns: {len(headsigns):,})")
    return trip_id_to_idx, trip_meta, headsigns


def format_seconds_hhmm(sec: int) -> str:
    total_mins = (sec // 60) % (24 * 60)
    return f"{total_mins // 60:02d}:{total_mins % 60:02d}"


def build_database(
    gtfs_path: Path,
    output_path: Path,
    route_networks_path: Path | None = None,
    tariff_path: Path | None = None,
) -> None:
    today = datetime.now(timezone.utc).date()
    min_date_int = int((today - timedelta(days=1)).strftime("%Y%m%d"))
    max_date_int = int((today + timedelta(days=35)).strftime("%Y%m%d"))
    print(f"Date window for active schedules: {min_date_int} to {max_date_int}")

    route_network_meta = load_route_networks_metadata(route_networks_path)

    with zipfile.ZipFile(gtfs_path, "r") as archive:
        bad = archive.testzip()
        if bad:
            raise ValueError(f"Corrupted ZIP entry: {bad}")

        for req in REQUIRED_GTFS_FILES:
            if not find_archive_member(archive, req):
                raise ValueError(f"Missing required GTFS file: {req}")

        service_id_to_idx, calendar_rows, calendar_date_rows = load_services(
            archive, min_date_int, max_date_int
        )
        if not service_id_to_idx:
            raise ValueError("No active services found inside the target date window")

        agencies = load_agencies(archive)
        raw_routes = load_routes(archive)
        fare_tier_rows = load_fare_tiers(archive, tariff_path)
        stop_id_to_raw_idx, raw_stops = load_stops(archive)
        trip_id_to_idx, trip_meta, headsigns = load_active_trips(
            archive, service_id_to_idx, raw_routes
        )
        if not trip_meta:
            raise ValueError("No active trips found inside the target date window")

        # Resolve city for each raw stop (including parent fallback)
        raw_stop_cities = [extract_city_from_stop_desc(s[6]) for s in raw_stops]
        for idx, st in enumerate(raw_stops):
            if not raw_stop_cities[idx] and st[5]:
                parent_idx = stop_id_to_raw_idx.get(st[5])
                if parent_idx is not None:
                    raw_stop_cities[idx] = raw_stop_cities[parent_idx]

        # Stream stop_times into a compact integer temp SQLite table to keep RAM low
        # and guarantee correct (t_idx, stop_sequence) ordering even on unsorted feeds.
        fd, tmp_st_path_str = tempfile.mkstemp(prefix="gtfs_st_", suffix=".sqlite")
        os.close(fd)
        tmp_st_path = Path(tmp_st_path_str)

        try:
            tmp_conn = sqlite3.connect(str(tmp_st_path))
            tmp_conn.execute("PRAGMA journal_mode=OFF")
            tmp_conn.execute("PRAGMA synchronous=OFF")
            tmp_conn.execute("PRAGMA temp_store=MEMORY")
            tmp_conn.execute("PRAGMA cache_size=-131072")
            tmp_conn.execute(
                """
                CREATE TABLE st (
                    t_idx INTEGER NOT NULL,
                    seq INTEGER NOT NULL,
                    s_idx INTEGER NOT NULL,
                    arr INTEGER NOT NULL,
                    dep INTEGER NOT NULL,
                    flags INTEGER NOT NULL
                )
                """
            )

            stop_times_member = find_archive_member(archive, "stop_times.txt")
            raw_s, text_s, reader = open_csv_reader(archive, stop_times_member)
            inserted_st = 0
            try:
                headers = next(reader, [])
                col_map = normalize_headers(headers)
                t_col = col_map.get("trip_id")
                s_col = col_map.get("stop_id")
                seq_col = col_map.get("stop_sequence")
                arr_col = col_map.get("arrival_time")
                dep_col = col_map.get("departure_time")
                pickup_col = col_map.get("pickup_type")
                dropoff_col = col_map.get("drop_off_type")
                if None in (t_col, s_col, seq_col, arr_col, dep_col):
                    raise ValueError("stop_times.txt is missing required columns")

                batch = []
                row_num = 1
                for row in reader:
                    row_num += 1
                    if not row:
                        continue
                    t_id = row[t_col].strip() if t_col < len(row) else ""
                    t_idx = trip_id_to_idx.get(t_id)
                    if t_idx is None:
                        continue

                    s_id = row[s_col].strip() if s_col < len(row) else ""
                    s_idx = stop_id_to_raw_idx.get(s_id)
                    if s_idx is None:
                        continue

                    seq_str = row[seq_col].strip() if seq_col < len(row) else ""
                    arr_str = row[arr_col].strip() if arr_col < len(row) else ""
                    dep_str = row[dep_col].strip() if dep_col < len(row) else ""

                    seq = parse_nonnegative_int(seq_str, "stop_sequence", row_num)
                    arr = parse_gtfs_time(arr_str, row_num)
                    dep = parse_gtfs_time(dep_str, row_num)
                    if arr is None and dep is None:
                        continue
                    if arr is None:
                        arr = dep
                    if dep is None:
                        dep = arr

                    pickup_val = row[pickup_col].strip() if pickup_col is not None and pickup_col < len(row) else ""
                    dropoff_val = row[dropoff_col].strip() if dropoff_col is not None and dropoff_col < len(row) else ""
                    pickup_allowed = 0 if pickup_val == "1" else 1
                    dropoff_allowed = 0 if dropoff_val == "1" else 2
                    flags = pickup_allowed | dropoff_allowed

                    batch.append((t_idx, seq, s_idx, arr, dep, flags))
                    inserted_st += 1
                    if len(batch) >= 50000:
                        tmp_conn.executemany("INSERT INTO st VALUES (?, ?, ?, ?, ?, ?)", batch)
                        batch.clear()

                if batch:
                    tmp_conn.executemany("INSERT INTO st VALUES (?, ?, ?, ?, ?, ?)", batch)
                    batch.clear()
            finally:
                text_s.close()
                raw_s.close()

            tmp_conn.commit()
            print(f"Filtered active stop_times rows: {inserted_st:,}")
            print("Sorting stop_times by trip and sequence...")
            tmp_conn.execute("CREATE INDEX idx_st_trip_seq ON st(t_idx, seq)")
            tmp_conn.commit()

            # Build patterns, deduplicated timing profiles, and per-pattern trips
            pattern_key_to_id: dict[tuple, int] = {}
            pattern_stops_raw: dict[int, tuple[int, ...]] = {}
            pattern_flags_raw: dict[int, tuple[int, ...]] = {}
            pattern_route_dir: dict[int, tuple[str, str]] = {}
            pattern_headsign_counts: dict[int, Counter] = defaultdict(Counter)
            pattern_shape_counts: dict[int, Counter] = defaultdict(Counter)

            profile_bytes_to_id: dict[bytes, int] = {}
            profile_list: list[tuple[int, int, bytes]] = []

            pattern_trips: dict[int, list[tuple[int, int, int, int]]] = defaultdict(list)

            # Route-level stats from real trips & stops
            route_trip_counts: Counter = Counter()
            route_min_start: dict[str, int] = {}
            route_max_start: dict[str, int] = {}
            route_service_mask_union: dict[str, int] = defaultdict(int)
            route_first_stop_counts: dict[str, Counter] = defaultdict(Counter)
            route_last_stop_counts: dict[str, Counter] = defaultdict(Counter)

            cal_mask_by_idx = {c[0]: c[1] for c in calendar_rows}

            used_raw_stop_indices: set[int] = set()
            used_route_ids: set[str] = set()
            sample_checks: list[tuple[int, int, int, int, list[tuple[int, int]]]] = []

            def flush_trip(t_idx: int | None, stops_seq: list[tuple[int, int, int, int]]) -> None:
                if t_idx is None or len(stops_seq) < 2:
                    return

                r_id, s_idx_cal, dir_id, h_idx, shape_id = trip_meta[t_idx]
                start_sec = stops_seq[0][2]

                stop_tuple = tuple(item[0] for item in stops_seq)
                flags_tuple = tuple(item[3] for item in stops_seq)
                p_key = (r_id, dir_id, stop_tuple, flags_tuple)
                p_id = pattern_key_to_id.get(p_key)
                if p_id is None:
                    p_id = len(pattern_key_to_id) + 1
                    pattern_key_to_id[p_key] = p_id
                    pattern_stops_raw[p_id] = stop_tuple
                    pattern_flags_raw[p_id] = flags_tuple
                    pattern_route_dir[p_id] = (r_id, dir_id)
                    used_raw_stop_indices.update(stop_tuple)
                    used_route_ids.add(r_id)

                pattern_headsign_counts[p_id][h_idx] += 1
                if shape_id:
                    pattern_shape_counts[p_id][shape_id] += 1

                route_trip_counts[r_id] += 1
                if r_id not in route_min_start or start_sec < route_min_start[r_id]:
                    route_min_start[r_id] = start_sec
                if r_id not in route_max_start or start_sec > route_max_start[r_id]:
                    route_max_start[r_id] = start_sec
                route_service_mask_union[r_id] |= cal_mask_by_idx.get(s_idx_cal, 0)
                route_first_stop_counts[r_id][stop_tuple[0]] += 1
                route_last_stop_counts[r_id][stop_tuple[-1]] += 1

                prof_buf = bytearray()
                prev_dep = start_sec
                for _, arr_sec, dep_sec, _ in stops_seq:
                    encode_svarint(arr_sec - prev_dep, prof_buf)
                    encode_svarint(dep_sec - arr_sec, prof_buf)
                    prev_dep = dep_sec

                prof_bytes = bytes(prof_buf)
                prof_id = profile_bytes_to_id.get(prof_bytes)
                if prof_id is None:
                    prof_id = len(profile_list)
                    profile_bytes_to_id[prof_bytes] = prof_id
                    profile_list.append((prof_id, len(stops_seq), prof_bytes))

                pattern_trips[p_id].append((start_sec, s_idx_cal, prof_id, h_idx))

                if len(sample_checks) < 200:
                    has_dwell = any(d > a for _, a, d, _ in stops_seq)
                    is_overnight = start_sec >= 86400
                    if len(sample_checks) < 100 or has_dwell or is_overnight:
                        sample_checks.append(
                            (
                                p_id,
                                start_sec,
                                s_idx_cal,
                                prof_id,
                                [(a, d) for _, a, d, _ in stops_seq],
                            )
                        )

            cur_t_idx: int | None = None
            cur_stops: list[tuple[int, int, int, int]] = []
            for t_idx, s_idx, arr_sec, dep_sec, flags in tmp_conn.execute(
                "SELECT t_idx, s_idx, arr, dep, flags FROM st ORDER BY t_idx, seq"
            ):
                if t_idx != cur_t_idx:
                    flush_trip(cur_t_idx, cur_stops)
                    cur_t_idx = t_idx
                    cur_stops = []
                cur_stops.append((s_idx, arr_sec, dep_sec, flags))
            flush_trip(cur_t_idx, cur_stops)

            # Determine active shape_ids and stream shapes.txt into tmp_conn if available
            pattern_top_shape: dict[int, str] = {}
            needed_shape_ids: set[str] = set()
            for p_id, sh_counts in pattern_shape_counts.items():
                if sh_counts:
                    top_sh = sh_counts.most_common(1)[0][0]
                    pattern_top_shape[p_id] = top_sh
                    needed_shape_ids.add(top_sh)

            shape_id_to_idx: dict[str, int] = {
                sh_id: idx for idx, sh_id in enumerate(sorted(needed_shape_ids))
            }
            shape_geoms_rows: list[tuple[int, bytes]] = []
            valid_shape_indices: set[int] = set()
            sample_shape_checks: list[tuple[int, list[tuple[float, float]]]] = []

            shapes_member = find_archive_member(archive, "shapes.txt")
            if shapes_member and shape_id_to_idx:
                print(f"Streaming shapes.txt for {len(shape_id_to_idx):,} active shapes...")
                tmp_conn.execute("DROP TABLE st")
                tmp_conn.execute(
                    """
                    CREATE TABLE sh (
                        sh_idx INTEGER NOT NULL,
                        seq INTEGER NOT NULL,
                        lat REAL NOT NULL,
                        lon REAL NOT NULL
                    )
                    """
                )

                raw_s, text_s, reader = open_csv_reader(archive, shapes_member)
                inserted_sh = 0
                try:
                    headers = next(reader, [])
                    col_map = normalize_headers(headers)
                    sh_id_col = col_map.get("shape_id")
                    sh_lat_col = col_map.get("shape_pt_lat")
                    sh_lon_col = col_map.get("shape_pt_lon")
                    sh_seq_col = col_map.get("shape_pt_sequence")
                    if None not in (sh_id_col, sh_lat_col, sh_lon_col, sh_seq_col):
                        batch = []
                        row_num = 1
                        for row in reader:
                            row_num += 1
                            if not row:
                                continue
                            sh_id = row[sh_id_col].strip() if sh_id_col < len(row) else ""
                            sh_idx = shape_id_to_idx.get(sh_id)
                            if sh_idx is None:
                                continue
                            lat_v = parse_optional_float(row[sh_lat_col].strip() if sh_lat_col < len(row) else "")
                            lon_v = parse_optional_float(row[sh_lon_col].strip() if sh_lon_col < len(row) else "")
                            seq_str = row[sh_seq_col].strip() if sh_seq_col < len(row) else ""
                            if lat_v is None or lon_v is None or not seq_str:
                                continue
                            seq_v = parse_nonnegative_int(seq_str, "shape_pt_sequence", row_num)
                            batch.append((sh_idx, seq_v, lat_v, lon_v))
                            inserted_sh += 1
                            if len(batch) >= 50000:
                                tmp_conn.executemany("INSERT INTO sh VALUES (?, ?, ?, ?)", batch)
                                batch.clear()
                        if batch:
                            tmp_conn.executemany("INSERT INTO sh VALUES (?, ?, ?, ?)", batch)
                            batch.clear()
                finally:
                    text_s.close()
                    raw_s.close()

                tmp_conn.commit()
                print(f"Filtered active shape points: {inserted_sh:,}")
                tmp_conn.execute("CREATE INDEX idx_sh_idx_seq ON sh(sh_idx, seq)")
                tmp_conn.commit()

                def flush_shape(sh_idx: int | None, pts: list[tuple[float, float]]) -> None:
                    if sh_idx is None or len(pts) < 2:
                        return
                    simplified = simplify_shape_points(pts, tolerance_meters=18.0)
                    if len(simplified) < 2:
                        return
                    blob = encode_shape_blob(simplified)
                    shape_geoms_rows.append((sh_idx, blob))
                    valid_shape_indices.add(sh_idx)
                    if len(sample_shape_checks) < 30:
                        expected_decoded = [
                            (round(lat * 100000.0) / 100000.0, round(lon * 100000.0) / 100000.0)
                            for lat, lon in simplified
                        ]
                        sample_shape_checks.append((sh_idx, expected_decoded))

                cur_sh_idx: int | None = None
                cur_pts: list[tuple[float, float]] = []
                for sh_idx, lat_v, lon_v in tmp_conn.execute(
                    "SELECT sh_idx, lat, lon FROM sh ORDER BY sh_idx, seq"
                ):
                    if sh_idx != cur_sh_idx:
                        flush_shape(cur_sh_idx, cur_pts)
                        cur_sh_idx = sh_idx
                        cur_pts = []
                    cur_pts.append((lat_v, lon_v))
                flush_shape(cur_sh_idx, cur_pts)

                print(f"Compressed {len(shape_geoms_rows):,} unique road shapes.")

            tmp_conn.close()
        finally:
            if tmp_st_path.exists():
                tmp_st_path.unlink()

        if not pattern_key_to_id:
            raise ValueError("No valid transit patterns produced")

        # Preserve parent_station records for every kept stop (transitively)
        kept_raw_stop_indices = set(used_raw_stop_indices)
        queue = list(kept_raw_stop_indices)
        while queue:
            idx = queue.pop()
            parent_id = raw_stops[idx][5]
            if parent_id:
                parent_raw_idx = stop_id_to_raw_idx.get(parent_id)
                if parent_raw_idx is not None and parent_raw_idx not in kept_raw_stop_indices:
                    kept_raw_stop_indices.add(parent_raw_idx)
                    queue.append(parent_raw_idx)

        raw_to_dense_stop: dict[int, int] = {}
        final_stops_rows = []
        for dense_idx, raw_idx in enumerate(sorted(kept_raw_stop_indices)):
            raw_to_dense_stop[raw_idx] = dense_idx
            s_id, s_code, s_name, s_lat, s_lon, parent_st, s_desc, p_code = raw_stops[raw_idx]
            final_stops_rows.append(
                (dense_idx, s_id, s_code, s_name, s_lat, s_lon, parent_st, s_desc, p_code)
            )

        # Build authoritative route metadata + cities + primary/time-window indicators
        route_resolved_meta: dict[str, tuple[str, str, str, str, str]] = {}
        group_routes_by_line_dir: dict[tuple[str, str], list[str]] = defaultdict(list)

        for r_id in used_route_ids:
            agency_id, short_name, long_name, route_type, route_desc = raw_routes[r_id]
            auth = route_network_meta.get(r_id)
            if auth:
                office_id, dir_code, alt_code = auth
            else:
                desc_parts = [p.strip() for p in re.split(r"[-–]", route_desc)]
                office_id = desc_parts[0] if len(desc_parts) >= 1 else ""
                dir_code = desc_parts[1] if len(desc_parts) >= 2 else ""
                alt_code = desc_parts[2] if len(desc_parts) >= 3 else ""

            orig_city = ""
            if route_first_stop_counts[r_id]:
                top_first_stop = route_first_stop_counts[r_id].most_common(1)[0][0]
                orig_city = raw_stop_cities[top_first_stop]

            dest_city = ""
            if route_last_stop_counts[r_id]:
                top_last_stop = route_last_stop_counts[r_id].most_common(1)[0][0]
                dest_city = raw_stop_cities[top_last_stop]

            route_resolved_meta[r_id] = (office_id, dir_code, alt_code, orig_city, dest_city)
            if office_id:
                group_routes_by_line_dir[(office_id, dir_code)].append(r_id)

        primary_route_ids: set[str] = set()
        for (office_id, dir_code), r_ids in group_routes_by_line_dir.items():
            best_r_id = max(
                r_ids,
                key=lambda rid: (
                    1 if route_resolved_meta[rid][2] in ("", "#", "0", "1", "2") else 0,
                    route_trip_counts[rid],
                    rid,
                ),
            )
            primary_route_ids.add(best_r_id)

        route_id_to_idx: dict[str, int] = {}
        final_routes_rows = []
        used_agency_ids: set[str] = set()

        for dense_r_idx, r_id in enumerate(sorted(used_route_ids)):
            route_id_to_idx[r_id] = dense_r_idx
            agency_id, short_name, long_name, route_type, route_desc = raw_routes[r_id]
            office_id, dir_code, alt_code, orig_city, dest_city = route_resolved_meta[r_id]
            used_agency_ids.add(agency_id)

            is_primary = 1 if (not office_id or r_id in primary_route_ids) else 0
            active_window = ""
            if not is_primary:
                min_s = route_min_start.get(r_id)
                max_s = route_max_start.get(r_id)
                mask_u = route_service_mask_union.get(r_id, 0)
                if mask_u == (1 << 5):  # Saturday only
                    active_window = "שבת/מוצ״ש"
                elif mask_u == (1 << 4):  # Friday only
                    active_window = "יום שישי"
                elif min_s is not None and max_s is not None and (max_s - min_s) <= 5 * 3600:
                    if min_s == max_s:
                        active_window = f"בשעה {format_seconds_hhmm(min_s)}"
                    else:
                        active_window = f"{format_seconds_hhmm(min_s)}–{format_seconds_hhmm(max_s)}"

            final_routes_rows.append(
                (
                    dense_r_idx,
                    r_id,
                    agency_id,
                    short_name,
                    long_name,
                    route_type,
                    route_desc,
                    office_id,
                    dir_code,
                    alt_code,
                    orig_city,
                    dest_city,
                    active_window,
                    is_primary,
                )
            )

        final_agency_rows = [
            (a_id, agencies.get(a_id, ""))
            for a_id in sorted(used_agency_ids)
        ]

        output_path.parent.mkdir(parents=True, exist_ok=True)
        if output_path.exists():
            output_path.unlink()

        conn = sqlite3.connect(str(output_path))
        try:
            conn.execute("PRAGMA journal_mode=MEMORY")
            conn.execute("PRAGMA synchronous=OFF")
            conn.execute("PRAGMA page_size=4096")

            conn.execute(
                """
                CREATE TABLE import_metadata (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE agency (
                    agency_id TEXT PRIMARY KEY,
                    agency_name TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE routes (
                    route_idx INTEGER PRIMARY KEY,
                    route_id TEXT UNIQUE NOT NULL,
                    agency_id TEXT NOT NULL,
                    route_short_name TEXT NOT NULL,
                    route_long_name TEXT NOT NULL,
                    route_type TEXT NOT NULL,
                    route_desc TEXT NOT NULL,
                    office_line_id TEXT NOT NULL DEFAULT '',
                    direction_code TEXT NOT NULL DEFAULT '',
                    line_alternative TEXT NOT NULL DEFAULT '',
                    origin_city TEXT NOT NULL DEFAULT '',
                    dest_city TEXT NOT NULL DEFAULT '',
                    active_window TEXT NOT NULL DEFAULT '',
                    is_primary_alt INTEGER NOT NULL DEFAULT 1
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE stops (
                    stop_idx INTEGER PRIMARY KEY,
                    stop_id TEXT UNIQUE NOT NULL,
                    stop_code TEXT NOT NULL,
                    stop_name TEXT NOT NULL,
                    stop_lat REAL,
                    stop_lon REAL,
                    parent_station TEXT NOT NULL,
                    stop_desc TEXT NOT NULL,
                    platform_code TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE calendar (
                    service_idx INTEGER PRIMARY KEY,
                    weekday_mask INTEGER NOT NULL,
                    start_date INTEGER NOT NULL,
                    end_date INTEGER NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE calendar_dates (
                    service_idx INTEGER NOT NULL,
                    date INTEGER NOT NULL,
                    exception_type INTEGER NOT NULL,
                    PRIMARY KEY (service_idx, date)
                ) WITHOUT ROWID
                """
            )
            conn.execute(
                """
                CREATE TABLE headsigns (
                    headsign_idx INTEGER PRIMARY KEY,
                    text TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE route_patterns (
                    pattern_id INTEGER PRIMARY KEY,
                    route_idx INTEGER NOT NULL,
                    direction_id TEXT NOT NULL,
                    headsign_idx INTEGER NOT NULL,
                    stop_count INTEGER NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE route_pattern_stops (
                    pattern_id INTEGER NOT NULL,
                    stop_sequence INTEGER NOT NULL,
                    stop_idx INTEGER NOT NULL,
                    flags INTEGER NOT NULL DEFAULT 3,
                    PRIMARY KEY (pattern_id, stop_sequence)
                ) WITHOUT ROWID
                """
            )
            conn.execute(
                """
                CREATE TABLE timing_profiles (
                    profile_id INTEGER PRIMARY KEY,
                    stop_count INTEGER NOT NULL,
                    data BLOB NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE pattern_schedules (
                    pattern_id INTEGER PRIMARY KEY,
                    trip_count INTEGER NOT NULL,
                    trips_blob BLOB NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE shape_geoms (
                    shape_idx INTEGER PRIMARY KEY,
                    geom BLOB NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE pattern_shapes (
                    pattern_id INTEGER PRIMARY KEY,
                    shape_idx INTEGER NOT NULL
                ) WITHOUT ROWID
                """
            )
            conn.execute(
                """
                CREATE TABLE fare_tiers (
                    mode TEXT NOT NULL,
                    tier_index INTEGER NOT NULL,
                    max_km REAL NOT NULL,
                    price_nis REAL NOT NULL,
                    transfer_minutes INTEGER NOT NULL,
                    PRIMARY KEY (mode, tier_index)
                ) WITHOUT ROWID
                """
            )

            conn.executemany("INSERT INTO agency VALUES (?, ?)", final_agency_rows)
            conn.executemany(
                "INSERT INTO routes VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                final_routes_rows,
            )
            conn.executemany(
                "INSERT INTO stops VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)", final_stops_rows
            )
            conn.executemany("INSERT INTO calendar VALUES (?, ?, ?, ?)", calendar_rows)
            conn.executemany(
                "INSERT INTO calendar_dates VALUES (?, ?, ?)", calendar_date_rows
            )
            conn.executemany(
                "INSERT INTO headsigns VALUES (?, ?)",
                [(idx, text) for idx, text in enumerate(headsigns)],
            )
            conn.executemany("INSERT INTO timing_profiles VALUES (?, ?, ?)", profile_list)
            conn.executemany("INSERT INTO shape_geoms VALUES (?, ?)", shape_geoms_rows)
            conn.executemany("INSERT INTO fare_tiers VALUES (?, ?, ?, ?, ?)", fare_tier_rows)

            pattern_rows = []
            pattern_stop_rows = []
            pattern_shape_rows = []
            schedule_rows = []
            total_trips_encoded = 0

            for p_id in sorted(pattern_stops_raw.keys()):
                r_id, dir_id = pattern_route_dir[p_id]
                r_idx = route_id_to_idx[r_id]
                stop_tuple = pattern_stops_raw[p_id]
                flags_tuple = pattern_flags_raw[p_id]
                top_headsign = pattern_headsign_counts[p_id].most_common(1)[0][0]
                pattern_rows.append((p_id, r_idx, dir_id, top_headsign, len(stop_tuple)))

                for seq_idx, (raw_s_idx, st_flags) in enumerate(zip(stop_tuple, flags_tuple), start=1):
                    pattern_stop_rows.append((p_id, seq_idx, raw_to_dense_stop[raw_s_idx], st_flags))

                top_shape_id = pattern_top_shape.get(p_id)
                if top_shape_id is not None:
                    sh_idx = shape_id_to_idx.get(top_shape_id)
                    if sh_idx is not None and sh_idx in valid_shape_indices:
                        pattern_shape_rows.append((p_id, sh_idx))

                trips_for_pattern = pattern_trips[p_id]
                trips_for_pattern.sort()
                blob = bytearray()
                prev_start = 0
                for start_sec, s_idx_cal, prof_id, h_idx in trips_for_pattern:
                    encode_uvarint(start_sec - prev_start, blob)
                    encode_uvarint(s_idx_cal, blob)
                    encode_uvarint(prof_id, blob)
                    encode_uvarint(h_idx, blob)
                    prev_start = start_sec

                schedule_rows.append((p_id, len(trips_for_pattern), bytes(blob)))
                total_trips_encoded += len(trips_for_pattern)

            conn.executemany("INSERT INTO route_patterns VALUES (?, ?, ?, ?, ?)", pattern_rows)
            conn.executemany(
                "INSERT INTO route_pattern_stops VALUES (?, ?, ?, ?)", pattern_stop_rows
            )
            conn.executemany("INSERT INTO pattern_shapes VALUES (?, ?)", pattern_shape_rows)
            conn.executemany("INSERT INTO pattern_schedules VALUES (?, ?, ?)", schedule_rows)

            metadata = {
                "created_utc": datetime.now(timezone.utc).isoformat(),
                "gtfs_source": gtfs_path.name,
                "gtfs_tables": "agency,routes,stops,calendar,calendar_dates,headsigns,route_patterns,route_pattern_stops,timing_profiles,pattern_schedules,shape_geoms,pattern_shapes,fare_tiers",
                "format_version": "7",
                "fast_storage": "true",
                "min_service_date": str(min_date_int),
                "max_service_date": str(max_date_int),
                "stop_count": str(len(final_stops_rows)),
                "route_count": str(len(final_routes_rows)),
                "pattern_count": str(len(pattern_rows)),
                "trip_count": str(total_trips_encoded),
                "shape_count": str(len(shape_geoms_rows)),
            }
            conn.executemany(
                "INSERT INTO import_metadata (key, value) VALUES (?, ?)",
                metadata.items(),
            )

            print("Creating minimal indexes...")
            conn.execute("CREATE UNIQUE INDEX idx_stops_stop_id ON stops(stop_id)")
            conn.execute("CREATE INDEX idx_stops_code ON stops(stop_code)")
            conn.execute("CREATE INDEX idx_stops_parent ON stops(parent_station)")
            conn.execute("CREATE INDEX idx_stops_lat_lon ON stops(stop_lat, stop_lon)")
            conn.execute("CREATE UNIQUE INDEX idx_routes_route_id ON routes(route_id)")
            conn.execute("CREATE INDEX idx_routes_short_name ON routes(route_short_name)")
            conn.execute("CREATE INDEX idx_routes_office_line ON routes(office_line_id)")
            conn.execute("CREATE INDEX idx_patterns_route_idx ON route_patterns(route_idx)")
            conn.execute(
                "CREATE INDEX idx_rps_stop_idx ON route_pattern_stops(stop_idx, pattern_id)"
            )
            conn.execute(
                "CREATE INDEX idx_calendar_dates_range ON calendar(start_date, end_date)"
            )
            conn.commit()

            print("Compacting database (VACUUM & ANALYZE)...")
            conn.execute("VACUUM")
            conn.execute("ANALYZE")

            integrity = conn.execute("PRAGMA integrity_check").fetchone()[0]
            if integrity != "ok":
                raise RuntimeError(f"SQLite integrity check failed: {integrity}")

            p_count_db = conn.execute("SELECT COUNT(*) FROM route_patterns").fetchone()[0]
            s_count_db = conn.execute("SELECT COUNT(*) FROM pattern_schedules").fetchone()[0]
            if p_count_db == 0 or p_count_db != s_count_db:
                raise RuntimeError(
                    f"Pattern/schedule count mismatch: {p_count_db} vs {s_count_db}"
                )

            fare_count_db = conn.execute("SELECT COUNT(*) FROM fare_tiers").fetchone()[0]
            if fare_count_db < 2:
                raise RuntimeError("Missing fare_tiers rows")

            for p_id, expected_start, expected_cal, expected_prof, expected_times in sample_checks:
                row = conn.execute(
                    "SELECT trip_count, trips_blob FROM pattern_schedules WHERE pattern_id = ?",
                    (p_id,),
                ).fetchone()
                if not row:
                    raise RuntimeError(f"Missing schedule for pattern {p_id}")
                t_count, t_blob = row
                pos = 0
                prev_start = 0
                matched = False
                for _ in range(t_count):
                    d_start, pos = decode_uvarint(t_blob, pos)
                    s_cal, pos = decode_uvarint(t_blob, pos)
                    pr_id, pos = decode_uvarint(t_blob, pos)
                    _, pos = decode_uvarint(t_blob, pos)
                    cur_start = prev_start + d_start
                    prev_start = cur_start
                    if cur_start == expected_start and s_cal == expected_cal and pr_id == expected_prof:
                        matched = True
                        break
                if not matched:
                    raise RuntimeError(f"Trip verification failed for pattern {p_id}")

                prof_row = conn.execute(
                    "SELECT stop_count, data FROM timing_profiles WHERE profile_id = ?",
                    (expected_prof,),
                ).fetchone()
                if not prof_row:
                    raise RuntimeError(f"Missing timing profile {expected_prof}")
                k_stops, p_blob = prof_row
                if k_stops != len(expected_times):
                    raise RuntimeError("Profile stop count mismatch")
                p_pos = 0
                prev_dep = expected_start
                for stop_idx in range(k_stops):
                    d_arr, p_pos = decode_svarint(p_blob, p_pos)
                    dwell, p_pos = decode_svarint(p_blob, p_pos)
                    arr_val = prev_dep + d_arr
                    dep_val = arr_val + dwell
                    prev_dep = dep_val
                    if (arr_val, dep_val) != expected_times[stop_idx]:
                        raise RuntimeError(
                            f"Exact time mismatch on profile {expected_prof}: "
                            f"got {(arr_val, dep_val)}, expected {expected_times[stop_idx]}"
                        )

            for sh_idx, expected_pts in sample_shape_checks:
                sh_row = conn.execute(
                    "SELECT geom FROM shape_geoms WHERE shape_idx = ?",
                    (sh_idx,),
                ).fetchone()
                if not sh_row:
                    raise RuntimeError(f"Missing shape_geoms for shape_idx {sh_idx}")
                decoded_pts = decode_shape_blob(bytes(sh_row[0]))
                if decoded_pts != expected_pts:
                    raise RuntimeError(f"Shape round-trip verification failed for {sh_idx}")

            print(
                f"Done! Stops: {len(final_stops_rows):,}, Routes: {len(final_routes_rows):,}, "
                f"Patterns: {len(pattern_rows):,}, Profiles: {len(profile_list):,}, "
                f"Shapes: {len(shape_geoms_rows):,}, PatternShapes: {len(pattern_shape_rows):,}, "
                f"Trips: {total_trips_encoded:,}"
            )
            print(f"Database created: {output_path} ({output_path.stat().st_size:,} bytes)")
        except Exception:
            conn.rollback()
            raise
        finally:
            conn.close()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--gtfs", required=True, help="Path to GTFS ZIP archive")
    parser.add_argument("--output", required=True, help="Path to output SQLite database")
    parser.add_argument("--route-networks", required=False, default=None, help="Path to RouteNetworksByDate.zip or ClusterToLine.zip")
    parser.add_argument("--tariff", required=False, default=None, help="Path to tarrif_2022.zip")
    args = parser.parse_args()

    gtfs_path = Path(args.gtfs)
    output_path = Path(args.output)
    route_networks_path = Path(args.route_networks) if args.route_networks else None
    tariff_path = Path(args.tariff) if args.tariff else None

    if not gtfs_path.is_file():
        raise FileNotFoundError(f"GTFS ZIP not found: {gtfs_path}")

    build_database(gtfs_path, output_path, route_networks_path, tariff_path)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"BUILD FAILED: {error}", file=sys.stderr)
        sys.exit(1)
