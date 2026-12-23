/-
The passages of the twisted torus knot through the crossings of its projection.
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Numbering the passages of a twist knot through its crossings

A twist knot with a band of `N = 2|n|` crossings and a clasp of two crossings passes its crossings
`2N + 4` times: through the clasp at the numbers `0, 1` and `N + 2, N + 3`, through the band at
`2, …, N + 1` and, backwards, at `N + 4, …, 2N + 3`.  The clasp is positive; the band is negative
for positive `n` and positive for negative `n`, and alternately over and under.
-/

namespace Knot.TwistSlot

/-- The number of crossings of the band. -/
def band (n : ℤ) : ℕ := (2 * n).natAbs

/-- The number of passages. -/
def count (n : ℤ) : ℕ := 2 * band n + 4

/-- The other passage through the crossing of a passage. -/
def partner (n : ℤ) (i : ℕ) : ℕ :=
  if i < 2 then band n + 3 - i
  else if i < band n + 2 then 2 * band n + 5 - i
  else if i < band n + 4 then band n + 3 - i
  else 2 * band n + 5 - i

/-- Whether a passage is the upper one at its crossing. -/
def isOver (n : ℤ) (i : ℕ) : Bool :=
  if i < 2 then decide (i = 1)
  else if i < band n + 2 then (decide (Even i) != decide (0 < n))
  else if i < band n + 4 then decide (i = band n + 3)
  else (decide (Even i) != decide (0 < n))

/-- Whether the crossing of a passage is positive. -/
def isPositive (n : ℤ) (i : ℕ) : Bool :=
  if i < 2 then true
  else if i < band n + 2 then decide (n < 0)
  else if i < band n + 4 then true
  else decide (n < 0)

theorem partner_lt {n : ℤ} {i : ℕ} (h : i < count n) : partner n i < count n := by
  simp only [partner, count] at *
  split_ifs <;> omega

theorem partner_partner {n : ℤ} {i : ℕ} (h : i < count n) : partner n (partner n i) = i := by
  simp only [partner, count] at *
  split_ifs <;> omega

theorem even_band (n : ℤ) : Even (band n) := ⟨n.natAbs, by simp [band, Int.natAbs_mul]; omega⟩

end Knot.TwistSlot
