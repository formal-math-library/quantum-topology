import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Rotation
import Canon.Published2.PlaneTwist.Basic

/-!
# Rotations of the plane by an angle that depends on the radius

`Canon.FourPuncturedSphere.rotation` turns every point of the complex plane about a centre by the
angle `2π t β(r²)`, where `r` is its distance from the centre.  It is the official twist of the
plane with this angle function, for the standard orientation.

## Main results

* `angle β hβ t`: the angle function `r ↦ 2π t β(r²)`.
* `rotation_eq_twist`: the two homeomorphisms agree.
-/

open scoped ContDiff

attribute [local instance] Complex.finrank_real_complex_fact

noncomputable section

namespace Published2.Links.PlaneTwist

/-- The angle function `r ↦ 2π t β(r²)` of a rotation with the profile `β` at the time `t`. -/
def angle (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (t : ℝ) : C(ℝ, ℝ) where
  toFun r := 2 * Real.pi * t * β (r ^ 2)
  continuous_toFun := continuous_const.mul (hβ.continuous.comp (continuous_pow 2))

/-- **Rotations by an angle that depends on the radius** are the official twists of the complex
plane, for every centre, every smooth profile and every time. -/
theorem rotation_eq_twist (c : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (t : ℝ) :
    Canon.FourPuncturedSphere.rotation c β hβ t =
      Published2.PlaneTwist.twist Complex.orientation c (angle β hβ t) := by
  ext z
  show c + (z - c) * Canon.FourPuncturedSphere.phase β t (z - c) =
    c + Complex.orientation.rotation (angle β hβ t ‖z - c‖ : ℝ) (z - c)
  rw [Complex.rotation, Real.Angle.toCircle_coe, Circle.coe_exp, mul_comm (z - c),
    Canon.FourPuncturedSphere.phase, Complex.normSq_eq_norm_sq]
  rfl

end Published2.Links.PlaneTwist

end
