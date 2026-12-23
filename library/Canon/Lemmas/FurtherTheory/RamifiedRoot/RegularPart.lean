/-
The regular part of a function of two variables with a double pole on the diagonal.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope

/-!
# The regular part at a double pole on the diagonal

A function of two variables that is analytic in the first one, up to a double pole without residue
on the diagonal, is continuous up to this pole, if it is continuous off the diagonal.

## Main result

* `FurtherTheory.exists_continuousOn_regularPart`: the regular part is continuous.
-/

noncomputable section

open Filter Set Metric
open scoped Topology Real

namespace FurtherTheory

/-- The regular part at a double pole on the diagonal is continuous. -/
theorem exists_continuousOn_regularPart {k : ℂ → ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ∀ w ∈ ball (0 : ℂ) ρ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ u in 𝓝[≠] w, k u w = 1 / (u - w) ^ 2 + g u)
    (h2 : ∀ w ∈ ball (0 : ℂ) ρ, ∀ u ∈ closedBall (0 : ℂ) ρ, u ≠ w →
      DifferentiableAt ℂ (fun u => k u w) u)
    (h3 : ContinuousOn (Function.uncurry k) (sphere (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ)) :
    ∃ E : ℂ → ℂ → ℂ, ContinuousOn (Function.uncurry E) (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ u ∈ ball (0 : ℂ) ρ, ∀ w ∈ ball (0 : ℂ) ρ, u ≠ w → k u w = 1 / (u - w) ^ 2 + E u w := by
  have hs : ∀ {z w : ℂ}, z ∈ sphere (0 : ℂ) ρ → w ∈ ball (0 : ℂ) ρ → z - w ≠ 0 := fun hz hw h => by
    rw [sub_eq_zero.1 h] at hz
    exact (mem_ball.1 hw).ne (mem_sphere.1 hz)
  refine ⟨fun u w => (2 * π * Complex.I)⁻¹ *
    ∮ z in C(0, ρ), (z - u)⁻¹ • (k z w - 1 / (z - w) ^ 2), ?_, fun u hu w hw huw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ↥(ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ)) θ => deriv (circleMap 0 ρ) θ •
        ((circleMap 0 ρ θ - x.1.1)⁻¹ •
          (k (circleMap 0 ρ θ) x.1.2 - 1 / (circleMap 0 ρ θ - x.1.2) ^ 2))) ?_ 0 (2 * π)
    have hm : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le
    have hk : Continuous fun y : ↥(ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) × ℝ =>
        k (circleMap 0 ρ y.2) y.1.1.2 :=
      h3.comp_continuous (f := fun y : ↥(ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) × ℝ =>
        (circleMap 0 ρ y.2, y.1.1.2)) (by fun_prop) fun y => ⟨hm _, y.1.2.2⟩
    simp only [deriv_circleMap, smul_eq_mul]
    refine Continuous.mul (by fun_prop) (Continuous.mul ?_ (hk.sub ?_))
    · exact Continuous.inv₀ (by fun_prop) fun y => hs (hm _) y.1.2.1
    · exact Continuous.div₀ (by fun_prop) (by fun_prop) fun y => pow_ne_zero 2 (hs (hm _) y.1.2.2)
  · obtain ⟨g, hg, hgk⟩ := h1 w hw
    set f := Function.update (fun u => k u w - 1 / (u - w) ^ 2) w (g w)
    have hfe : ∀ v ≠ w, f v = k v w - 1 / (v - w) ^ 2 := fun v hv => Function.update_of_ne hv _ _
    have hfw : f =ᶠ[𝓝 w] g := by
      filter_upwards [eventually_nhdsWithin_iff.1 hgk] with v hv
      rcases eq_or_ne v w with rfl | hvw
      · exact Function.update_self _ _ _
      · rw [hfe v hvw, hv hvw, add_sub_cancel_left]
    have hf : DifferentiableOn ℂ f (closedBall 0 ρ) := fun v hv => by
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases eq_or_ne v w with rfl | hvw
      · exact hg.differentiableAt.congr_of_eventuallyEq hfw
      · have h4 : DifferentiableAt ℂ (fun v => k v w - 1 / (v - w) ^ 2) v :=
          (h2 w hw v hv hvw).sub (((differentiableAt_const _).div (by fun_prop)
            (pow_ne_zero 2 (sub_ne_zero.2 hvw))))
        exact h4.congr_of_eventuallyEq ((eventually_ne_nhds hvw).mono fun y hy => hfe y hy)
    have h5 := hf.circleIntegral_sub_inv_smul hu
    rw [circleIntegral.integral_congr hρ.le (g := fun z => (z - u)⁻¹ • (k z w - 1 / (z - w) ^ 2))
      fun z hz => congrArg ((z - u)⁻¹ • ·) (hfe z (sub_ne_zero.1 (hs hz hw))), hfe u huw] at h5
    simp only [h5]
    rw [smul_eq_mul, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, add_sub_cancel]

end FurtherTheory

end
