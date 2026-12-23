/-
Lines through short loops.
-/
import Canon.Lemmas.Geometry.CATZero.RadialScaling
import Canon.Lemmas.Geometry.CATZero.ShortLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Lines through short loops

A window of length `π` of a short loop spans a half-plane at the origin: the points of the line at
distance `1` from the origin are the unit points at the angles `t + arctan s` scaled by
`√(1 + s ^ 2)`, and this line is a local geodesic.

## Main results

* `Metric.RadialStructure.IsShortLoop.isLocalGeodesicOn_line`: these lines are local geodesics.
-/

open Set Real

namespace Metric.RadialStructure

variable {X : Type*} [PseudoMetricSpace X] {R : RadialStructure X} {θ : ℝ} {ζ : ℝ → X}

/-- **Lines through short loops.** The line at distance `1` from the origin over the window
about `t`, at an affine parameter, is a local geodesic. -/
theorem IsShortLoop.isLocalGeodesicOn_line (h : R.IsShortLoop θ ζ) (hG : HasGeodesics X)
    (t c d : ℝ) (I : Set ℝ) :
    IsLocalGeodesicOn (fun s => R.scale √(1 + (c + d * s) ^ 2) (ζ (t + arctan (c + d * s))))
      |d| I := by
  intro s _
  obtain ⟨δ, hδ, hloc⟩ := h.inner_eq (t + arctan (c + d * s))
  obtain ⟨ε, hε, hε'⟩ := Metric.continuousAt_iff.1
    ((by fun_prop : Continuous fun s => t + arctan (c + d * s)).continuousAt (x := s)) δ hδ
  refine ⟨ε, hε, fun x hx y hy => ?_⟩
  have e := R.sq_dist_scale hG (sqrt_nonneg (1 + (c + d * x) ^ 2))
    (sqrt_nonneg (1 + (c + d * y) ^ 2)) (ζ (t + arctan (c + d * x))) (ζ (t + arctan (c + d * y)))
  rw [h.norm_eq_one, h.norm_eq_one, hloc _ (hε' hx.2) _ (hε' hy.2), add_sub_add_left_eq_sub,
    cos_sub, cos_arctan, cos_arctan, sin_arctan, sin_arctan] at e
  have hpx : 0 < 1 + (c + d * x) ^ 2 := by positivity
  have hpy : 0 < 1 + (c + d * y) ^ 2 := by positivity
  have hx0 := (sqrt_pos.2 hpx).ne'
  have hy0 := (sqrt_pos.2 hpy).ne'
  rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, e, mul_pow, sq_abs, sq_abs,
    sq_sqrt hpx.le, sq_sqrt hpy.le]
  field_simp
  ring

end Metric.RadialStructure
