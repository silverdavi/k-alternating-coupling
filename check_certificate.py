"""Independent arithmetic audit of the finite obstruction, Python 3.10+.

The input is the leaf data embedded in the Lean file. Ignore the proposed
permutation codes. Instead compute a canonical representative by trying all
24 permutations of rows and sorting the four columns.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from pathlib import Path
import re

def require(test, reason):
    if not test:
        raise ValueError(reason)


@cache
def orbit(s):
    require(0 <= s < 2**16, "invalid 4 by 4 subset")
    columns = tuple((s >> j) & 15 for j in range(0, 16, 4))
    return min(tuple(sorted(sum(1 << p[i] for i in range(4) if c & (1 << i))
                            for c in columns)) for p in permutations(range(4)))


def rectangle(i, j):
    return orbit(sum(((1 << i)-1) << (4*y) for y in range(j)))


def check():
    text = Path(__file__).with_name("AlternatingCoupling.lean").read_text()
    tree = text.split("def witness : Cert :=", 1)[1].split("def lhs", 1)[0]
    leaves = re.findall(r"\.leaf\s+([0-9 ]+)\)", tree)
    require(len(leaves) == 240, "leaf count")
    coeff = Counter()
    for leaf in leaves:
        w, a, b, c, d, *perms = map(int, leaf.split())
        require(w > 0 and len(perms) == 8, "invalid weight or arity")
        # Sum of nonnegative expressions. Subsets can occur repeatedly.
        for direction,sign in [(0,-1),(b,1),(c,1),(d,1),
                               (b|c,-1),(b|d,-1),(c|d,-1),(b|c|d,1)]:
            coeff[orbit(a | direction)] += w * sign
    total = Fraction(0)
    for j,v in enumerate((0,2,3,3,3)):
        total += v * coeff.pop(rectangle(4,j), 0)
    for i,v in enumerate((2,3,3), 1):
        weight = coeff.pop(rectangle(i,2))
        require(coeff.pop(rectangle(i,1)) == -weight, "unpaired rectangle")
        upper = Fraction(v,3)
        lower = upper - Fraction(2,9999)
        total += weight * (upper if weight >= 0 else lower)
    require(all(c == 0 for c in coeff.values()), "uncancelled terms")
    require(total < 0, "no contradiction")
    print("All 240 positive multiples combined using exact integers.")
    print("A nonnegative sum would be bounded above by", total)
    print("Finite certificate passed.")


if __name__ == "__main__":
    check()
