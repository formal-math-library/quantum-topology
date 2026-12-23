/-
The full turn of a vertical cylinder, as an isotopy of the front face of a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A vertical cylinder turned once

The points of a vertical cylinder round the axis over `(x₀, 0)` are turned about this axis.  The
angle depends on the height and on the distance from the axis: it is a full turn in the middle of
the cylinder and vanishes near its boundary.

## Main definitions

* `FurtherNotions.RelativeHandlebody.spin x₀ θ`: the rotation by the angle `θ` about the vertical axis.
* `FurtherNotions.RelativeHandlebody.turn x₀ α β u`: the turn at the time `u`, where the angle is the
  product of `2 π u`, of the function `α` of the height and of the function `β` of the squared
  distance from the axis.

## Main results

* `FurtherNotions.RelativeHandlebody.isFaceIsotopy_turn`: the turn is an isotopy of the front face when
  the cylinder lies off the floor, the ceiling and the feet there.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The rotation of space by the angle `θ` about the vertical axis over the point `(x₀, 0)`. -/
def spin (x₀ θ : ℝ) (p : Space) : Space :=
  !₂[x₀ + (p 0 - x₀) * Real.cos θ - p 1 * Real.sin θ,
    (p 0 - x₀) * Real.sin θ + p 1 * Real.cos θ, p 2]

variable {x₀ : ℝ}

/-- The first coordinate of a rotated point. -/
@[simp] theorem spin_apply_zero (x₀ θ : ℝ) (p : Space) :
    spin x₀ θ p 0 = x₀ + (p 0 - x₀) * Real.cos θ - p 1 * Real.sin θ :=
  rfl

/-- The second coordinate of a rotated point. -/
@[simp] theorem spin_apply_one (x₀ θ : ℝ) (p : Space) :
    spin x₀ θ p 1 = (p 0 - x₀) * Real.sin θ + p 1 * Real.cos θ :=
  rfl

/-- The rotation about a vertical axis keeps the height. -/
@[simp] theorem spin_apply_two (x₀ θ : ℝ) (p : Space) : spin x₀ θ p 2 = p 2 :=
  rfl

/-- The rotation by the angle zero is the identity. -/
theorem spin_zero (x₀ : ℝ) (p : Space) : spin x₀ 0 p = p := by
  ext i
  fin_cases i <;> simp

/-- The rotation by a number of full turns is the identity. -/
theorem spin_int_mul_two_pi (x₀ : ℝ) (m : ℤ) (p : Space) : spin x₀ (m * (2 * Real.pi)) p = p := by
  have h : Real.sin (m * (2 * Real.pi)) = 0 :=
    Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩
  ext i
  fin_cases i <;> simp [Real.cos_int_mul_two_pi, h]

/-- The angles of two rotations about one axis add up. -/
theorem spin_spin (x₀ θ θ' : ℝ) (p : Space) : spin x₀ θ (spin x₀ θ' p) = spin x₀ (θ' + θ) p := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- The squared distance of a point from the vertical axis over `(x₀, 0)`. -/
def axisDist (x₀ : ℝ) (p : Space) : ℝ :=
  (p 0 - x₀) ^ 2 + p 1 ^ 2

/-- The rotation keeps the distance from the axis. -/
theorem axisDist_spin (x₀ θ : ℝ) (p : Space) : axisDist x₀ (spin x₀ θ p) = axisDist x₀ p := by
  simp only [axisDist, spin_apply_zero, spin_apply_one]
  linear_combination ((p 0 - x₀) ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The turn, at the time `u`, of the points round the vertical axis over `(x₀, 0)`: the angle is
`2 π u α β`, for `α` at the height of the point and `β` at its squared distance from the axis. -/
def turn (x₀ : ℝ) (α β : ℝ → ℝ) (u : ℝ) (p : Space) : Space :=
  spin x₀ (2 * Real.pi * u * (α (p 2) * β (axisDist x₀ p))) p

variable {α β : ℝ → ℝ}

/-- Two turns of the cylinder add up. -/
theorem turn_turn (u u' : ℝ) (p : Space) :
    turn x₀ α β u (turn x₀ α β u' p) = turn x₀ α β (u' + u) p := by
  simp only [turn, axisDist_spin, spin_apply_two, spin_spin]
  congr 1
  ring

/-- At the time zero nothing is turned. -/
theorem turn_zero (p : Space) : turn x₀ α β 0 p = p := by
  simp [turn, spin_zero]

/-- A point does not move where the product of the two functions is zero. -/
theorem turn_of_eq_zero (u : ℝ) {p : Space} (h : α (p 2) * β (axisDist x₀ p) = 0) :
    turn x₀ α β u p = p := by
  rw [turn, h, mul_zero, spin_zero]

/-- At the time `1` a point is back at its place where the product of the two functions is an
integer. -/
theorem turn_one_of_eq_int {p : Space} {m : ℤ} (h : α (p 2) * β (axisDist x₀ p) = m) :
    turn x₀ α β 1 p = p := by
  rw [turn, h, mul_one, mul_comm, spin_int_mul_two_pi]

/-- The turn of the cylinder is smooth in the time and the point. -/
theorem contDiff_turn (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun q : ℝ × Space => turn x₀ α β q.1 q.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun q : ℝ × Space =>
      2 * Real.pi * q.1 * (α (q.2 2) * β (axisDist x₀ q.2)) :=
    (contDiff_const.mul contDiff_fst).mul ((hα.comp (h 2)).mul
      (hβ.comp ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2))))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (((h 0).sub contDiff_const).mul hθ.cos)).sub ((h 1).mul hθ.sin)
  · exact (((h 0).sub contDiff_const).mul hθ.sin).add ((h 1).mul hθ.cos)
  · exact h 2

/-- The turn of a vertical cylinder is an isotopy of the front face when it moves no point on the
floor, on the ceiling or in a foot there. -/
theorem isFaceIsotopy_turn {s t : ℕ} {h : ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ p ∈ {p | p 2 ≤ 0} ∪ balls (standardFeet s 0), α (p 2) * β (axisDist x₀ p) = 0)
    (h1 : ∀ p ∈ {p | h ≤ p 2} ∪ balls (standardFeet t h), α (p 2) * β (axisDist x₀ p) = 0) :
    Handlebody.IsFaceIsotopy s t h h (turn x₀ α β) where
  contDiff := contDiff_turn hα hβ
  zero := funext turn_zero
  exists_inverse u := ⟨turn x₀ α β (-u),
    (contDiff_turn hα hβ).comp (contDiff_const.prodMk contDiff_id), fun p => by
      rw [turn_turn, add_neg_cancel, turn_zero], fun p => by
      rw [turn_turn, neg_add_cancel, turn_zero]⟩
  floor u p hp := turn_of_eq_zero u (h0 p hp)
  ceiling := ⟨fun _ => 0, (sub_self h).symm, fun u p hp => by
    rw [turn_of_eq_zero u (h1 p hp), raise_zero, id]⟩

end FurtherNotions.RelativeHandlebody

end
