/-
The full turn of a hole of the sphere with three holes.
-/
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing

/-!
# The full turn of a hole

The turn of the collar of the second hole of the sphere with three holes, whose circle becomes the
seam of the torus glued from the sphere.

* `FurtherTheory.SMoveTorus.holeTurn`: the turn.
* `FurtherTheory.SMoveTorus.isDiscHomeo_holeTurn`: it respects the holes.
-/

open Metric
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The turn of the collar of the second hole of the sphere. -/
def holeTurn : threeHoled.surface.carrier ≃ₜ threeHoled.surface.carrier :=
  StereoSphere.turnMap 2 (2 * Real.pi) (1 / 2) (3 / 5)

/-- It moves only the points of the collar. -/
theorem turn_eq_self {z : ℂ} (hz : ‖z - 2‖ ≤ 1 / 2 ∨ 3 / 5 ≤ ‖z - 2‖) :
    Surface.Planar.turn 2 (2 * Real.pi) (1 / 2) (3 / 5) z = z := by
  rcases hz with hz | hz
  · rw [Surface.Planar.turn_of_le (by norm_num) hz, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I]
    ring
  · exact Surface.Planar.turn_of_ge (by norm_num) hz

/-- A point near another hole is off the collar. -/
theorem le_norm_sub_two {a z : ℂ} (ha : 2 ≤ ‖a - 2‖) (hz : ‖z - a‖ ≤ 1 / 2) :
    3 / 5 ≤ ‖z - 2‖ := by
  have h := norm_sub_norm_le (a - 2) (a - z)
  rw [norm_sub_rev a z, sub_sub_sub_cancel_left] at h
  linarith

/-- It respects the parametrisations of the holes. -/
theorem isDiscHomeo_holeTurn : IsDiscHomeo (_root_.Equiv.refl threeHoled.index) holeTurn := by
  refine ⟨StereoSphere.preserves_turnMap _ _ _ _ (by norm_num), fun k w hw => ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  refine (StereoSphere.sphereMap_model _ _).trans (congrArg (fun z : ℂ => StereoSphere.model z)
    (turn_eq_self ?_))
  have hw' : ‖w / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  fin_cases k
  · exact .inr (le_norm_sub_two (a := 0) (by simp) (by simpa using hw'))
  · exact .inl (by simpa using hw')
  · exact .inr (le_norm_sub_two (a := 4) (by norm_num) (by norm_num; simpa using hw'))

end FurtherTheory.SMoveTorus

end
