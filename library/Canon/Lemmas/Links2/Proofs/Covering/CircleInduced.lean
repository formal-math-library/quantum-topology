/-
The infinite cyclic cover of a map to the circle in the proofs and in the official definitions.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CyclicLift.CircleCover
import Canon.Published2.Covering.CircleInduced

/-!
# The infinite cyclic cover of a map to the circle

The proofs take the circle of unit complex numbers, the official definition the quotient `ℝ / ℤ`.
For maps that correspond under the standard homeomorphism of the two circles the covers are
homeomorphic over the base, the angle being divided by `2 π`.

## Main definition

* `Published2.Links.CircleInduced.homeomorph`: the homeomorphism of the covers.

## Main results

* `Published2.Links.CircleInduced.proj_homeomorph`: it commutes with the projections.
* `Published2.Links.CircleInduced.height_symm_downShift`: the official down shift lowers the angle
  by `2 π`.
-/

open Real

noncomputable section

namespace Published2.Links.CircleInduced

variable {X : Type*} [TopologicalSpace X]

/-- A map to the unit circle of the complex plane as a map to the circle `ℝ / ℤ`. -/
def toAddCircle (φ : C(X, Circle)) : C(X, AddCircle (1 : ℝ)) :=
  ContinuousMap.comp ⟨_, (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩ φ

/-- A real number lies over the value of a map at a point for `ℝ / ℤ` exactly when `2 π` times the
number is an angle of that value. -/
theorem toAddCircle_apply_eq_iff (φ : C(X, Circle)) (x : X) (t : ℝ) :
    toAddCircle φ x = t ↔ φ x = Circle.exp (2 * π * t) := by
  refine (Equiv.symm_apply_eq (AddCircle.homeomorphCircle one_ne_zero).toEquiv).trans ?_
  rw [show (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).toEquiv (t : AddCircle (1 : ℝ)) =
    Circle.exp (2 * π * t) by
      refine (AddCircle.homeomorphCircle_apply one_ne_zero _).trans ?_
      rw [AddCircle.toCircle_apply_mk, div_one]]

/-- The cover of the proofs is homeomorphic to the official one: a point with an angle goes to the
same point with the angle divided by `2 π`. -/
def homeomorph (φ : C(X, Circle)) :
    Canon.CircleCover φ ≃ₜ Published2.Covering.CircleInduced (toAddCircle φ) where
  toFun y := ⟨(y.1.1, y.1.2 / (2 * π)), (toAddCircle_apply_eq_iff φ _ _).2 (by
    rw [mul_div_cancel₀ _ two_pi_pos.ne']; exact y.2)⟩
  invFun z := ⟨(z.1.1, 2 * π * z.1.2), (toAddCircle_apply_eq_iff φ _ _).1 z.2⟩
  left_inv y := Subtype.ext (Prod.ext rfl (mul_div_cancel₀ _ two_pi_pos.ne'))
  right_inv z := Subtype.ext (Prod.ext rfl (mul_div_cancel_left₀ _ two_pi_pos.ne'))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism commutes with the projections to the base. -/
@[simp]
theorem proj_homeomorph (φ : C(X, Circle)) (y : Canon.CircleCover φ) :
    Published2.Covering.CircleInduced.proj (toAddCircle φ) (homeomorph φ y) =
      Canon.CircleCover.proj φ y :=
  rfl

/-- The official covering transformation is the one that lowers the angle by `2 π`. -/
theorem height_symm_downShift (φ : C(X, Circle)) (y : Canon.CircleCover φ) :
    Canon.CircleCover.height φ ((homeomorph φ).symm
      (Published2.Covering.CircleInduced.downShift (toAddCircle φ) (homeomorph φ y))) =
      Canon.CircleCover.height φ y - 2 * π := by
  show 2 * π * (y.1.2 / (2 * π) - 1) = y.1.2 - 2 * π
  rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne', mul_one]

end Published2.Links.CircleInduced
