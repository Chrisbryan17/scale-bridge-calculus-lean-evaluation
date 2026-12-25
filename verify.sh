#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
MATHLIB="$(cd -- "${1:?Provide pinned mathlib4 directory}" && pwd)"
EXPECTED=e86f23e172cc8d75b228f48505d2747c83f36455c75e7190d8267757da23b4fb
printf '%s  %s\n' "$EXPECTED" "$ROOT/SBC.lean" | sha256sum -c -
test "$(git -C "$MATHLIB" rev-parse HEAD)" = 4933b980c2aa7e78c8102ee2c8afaaf0fb790c37
lean --version | grep -F 513160ea59dfd60defec325636bbc5215a8a6e7e
AUDIT="$(mktemp --suffix=.lean)"
LOG="$(mktemp)"
trap 'rm -f -- "$AUDIT" "$LOG"' EXIT
python3 - "$ROOT/SBC.lean" "$AUDIT" "$ROOT/axiom-declarations.txt" <<'PY'
from pathlib import Path
import re,sys
src=Path(sys.argv[1]).read_bytes()
ns,names=[],[]
for line in src.decode().splitlines():
    m=re.match(r'^\s*namespace\s+(\S+)',line)
    if m:
        ns.append(m[1]); continue
    m=re.match(r'^\s*end\s+(\S+)',line)
    if m and ns and m[1]==ns[-1]:
        ns.pop(); continue
    m=re.match(r'^\s*(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([^\s(:{]+)',line)
    if m:
        names.append('.'.join(ns+[m[1]]))
assert len(names)==len(set(names))==145
assert names==Path(sys.argv[3]).read_text().splitlines()
Path(sys.argv[2]).write_bytes(src+b'\n'+('\n'.join('#print axioms '+n for n in names)+'\n').encode())
PY
cd -- "$MATHLIB"
lake env lean "$ROOT/SBC.lean"
lake env lean "$AUDIT" > "$LOG"
cat "$LOG"
python3 - "$LOG" "$ROOT/axiom-declarations.txt" <<'PY'
import re,sys
from pathlib import Path
lines=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",Path(sys.argv[1]).read_text(),re.M)
assert [name for name,_ in lines]==Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==145
allowed={"propext","Classical.choice","Quot.sound"}
for _,line in lines:
    assert set(filter(None,(x.strip() for x in line.split(","))))<=allowed
print("PASS: 145 theorem/lemma declarations; no nonstandard axioms.")
PY
