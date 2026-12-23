import Canon.Lemmas.Lescop.GapMatrix
import Canon.Published3.Alexander.ColouredCornerWeight

/-!
# Weights of the corners of a coloured crossing

The strands of a braid run downwards in the proof, whose corners below, right, above and left of a
crossing are the official corners north, west, south and east. For colours `v²` and `u²` on top,
from the left, the weights in the proof are the official ones times `u / v`, at all corners.

## Main results

* `Published3.Links.CornerWeight.cornerWeight_eq`: the weights of a corner.
-/

namespace Published3.Links.CornerWeight

variable {R : Type*} [CommRing R]

/-- The official name of a corner, once the crossing is turned upside down. -/
def corner (k : ZMod 4) : BorderedKnot.Corner :=
  if k = 0 then .north else if k = 1 then .west else if k = 2 then .south else .east

/-- **The weight of a corner** of a coloured crossing. -/
theorem cornerWeight_eq (b : Bool) (u v : Rˣ) (k : ZMod 4) :
    Lescop.cornerWeight b (v ^ 2) (u ^ 2) k =
      ((u / v * colouredCornerWeight (if b then 1 else -1) u v (corner k) : Rˣ) : R) := by
  have hu : (u : R) * (u⁻¹ : Rˣ) = 1 := u.mul_inv
  have hv : (v : R) * (v⁻¹ : Rˣ) = 1 := v.mul_inv
  have h₁ : (1 : ZMod 4) ≠ 0 := by decide
  have h₂ : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 := by decide
  have h₃ : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    revert k
    decide
  all_goals
    cases b <;>
    simp [Lescop.cornerWeight, colouredCornerWeight, corner, div_eq_mul_inv, h₁, h₂, h₃]
  all_goals
    first
    | ring1
    | linear_combination -(u : R) ^ 2 * hv
    | linear_combination -((v⁻¹ : Rˣ) : R) ^ 2 * hu

end Published3.Links.CornerWeight
