/-
Lemmas only: the points that one square refined nine times pairs inside it, with bumps.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.SharePairing
import Mathlib.Order.Interval.Finset.Nat

/-!
# The inner points of a square with bumps

In a square refined `k` times, in coordinates `0` to `k`, bumps may raise two by two spots two
steps inside: the centre of a spot leaves and nine points above it come, joined upright to the
eight points on its rim.  What a square refined nine times pairs among itself are its inner points
without the inner neighbours of single points on its sides, after the bumps
(`FloerLinks.Detection.innerShare`).

## Main definitions

* `FloerLinks.Detection.IsInnerSpot`, `FloerLinks.Detection.ArePointNeighbours`
* `FloerLinks.Detection.innerShare`
-/

namespace FloerLinks.Detection

/-- The spot with lowest corner `b` is inside the square, two steps off its sides. -/
def IsInnerSpot (k : ℕ) (b : ℕ × ℕ) : Prop :=
  2 ≤ b.1 ∧ b.1 + 4 ≤ k ∧ 2 ≤ b.2 ∧ b.2 + 4 ≤ k

/-- Two spots have no point in common. -/
def AreApart (b b' : ℕ × ℕ) : Prop :=
  b.1 + 3 ≤ b'.1 ∨ b'.1 + 3 ≤ b.1 ∨ b.2 + 3 ≤ b'.2 ∨ b'.2 + 3 ≤ b.2

/-- The nine points of a spot. -/
def spotPoints (b : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc b.1 (b.1 + 2) ×ˢ Finset.Icc b.2 (b.2 + 2)

/-- Neighbours in the lattice after bumps, `true` for the points raised: a step in the plane at one
height, the raised ones staying on one spot, or an upright step on a spot. -/
def ArePointNeighbours (B : List (ℕ × ℕ)) (x y : (ℕ × ℕ) × Bool) : Prop :=
  (x.2 = y.2 ∧ IsGridStep x.1 y.1 ∧
    (x.2 = true → ∃ b ∈ B, x.1 ∈ spotPoints b ∧ y.1 ∈ spotPoints b)) ∨
    (x.2 ≠ y.2 ∧ x.1 = y.1 ∧ ∃ b ∈ B, x.1 ∈ spotPoints b)

/-- The points that a square refined nine times pairs inside it: the points raised and the inner
points other than the centres of the spots and the inner neighbours of the single points. -/
def innerShare (d : Fin 4 → Option (Fin 4)) (B : List (ℕ × ℕ)) : Set ((ℕ × ℕ) × Bool) :=
  {x | (x.2 = true ∧ ∃ b ∈ B, x.1 ∈ spotPoints b) ∨
    (x.2 = false ∧ x.1 ∈ boardPoints ∧ x.1 ∉ singlePoints d ∧
      ∀ b ∈ B, x.1 ≠ (b.1 + 1, b.2 + 1))}

end FloerLinks.Detection
