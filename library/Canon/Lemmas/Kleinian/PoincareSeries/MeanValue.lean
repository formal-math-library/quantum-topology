/-
The value of a holomorphic function is controlled by its integral norm on a disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.EntireSquare

/-!
# The mean value inequality for integrable holomorphic functions

## Main results

* `Kleinian.PoincareSeries.mul_norm_le_setIntegral_norm`: `π R² ‖f c‖ ≤ ∫ ‖f‖` over the disc
  about `c` of radius `R`.
* `Kleinian.PoincareSeries.exists_locallyBounded`: holomorphic functions with bounded integral
  norm are locally bounded, uniformly.
-/

open MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace Kleinian.PoincareSeries

variable {f : ℂ → ℂ} {D : Set ℂ}

/-- The norm at the centre, times the area, is at most the integral of the norm over the disc. -/
theorem mul_norm_le_setIntegral_norm {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hR : 0 < R) :
    π * R ^ 2 * ‖f c‖ ≤ ∫ z in ball c R, ‖f z‖ := by
  have hg : DifferentiableOn ℂ (fun z => f (c + z)) (closedBall 0 R) :=
    hf.comp (differentiableOn_id.const_add c) fun z hz => by
      simpa [mem_closedBall, dist_eq_norm] using hz
  have h := norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : ℂ) R))
    fun z => f (c + z)
  rw [StableMappingClass.Moduli.setIntegral_ball_eq_of_differentiableOn hg hR, norm_smul,
    Real.norm_of_nonneg (by positivity), add_zero] at h
  refine h.trans_eq ?_
  have hpre : ball (0 : ℂ) R = (c + ·) ⁻¹' ball c R := by
    ext z; simp [dist_eq_norm]
  rw [hpre]
  exact (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding (fun z => ‖f z‖) _

/-- Near each point of an open set the holomorphic functions on it are bounded by a multiple of
their integral norms. -/
theorem exists_locallyBounded (hD : IsOpen D) {c : ℂ} (hc : c ∈ D) :
    ∃ r > 0, ball c r ⊆ D ∧ ∃ A, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D →
      IntegrableOn (fun z => ‖f z‖) D → ∀ z ∈ ball c r, ‖f z‖ ≤ A * ∫ w in D, ‖f w‖ := by
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hc)
  refine ⟨R / 2, half_pos hR, fun z hz => hsub ((ball_subset_ball (by linarith)).trans
    ball_subset_closedBall hz), (π * (R / 2) ^ 2)⁻¹, fun f hf hi z hz => ?_⟩
  have hzs : closedBall z (R / 2) ⊆ D := (closedBall_subset_closedBall' (by
    linarith [mem_ball.1 hz])).trans hsub
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_norm_le_setIntegral_norm (hf.mono hzs) (half_pos hR)).trans
    (setIntegral_mono_set hi (ae_of_all _ fun w => norm_nonneg _)
      (ball_subset_closedBall.trans hzs).eventuallyLE)

end Kleinian.PoincareSeries
