/-
Connections with small energy are bounded in L⁴, in adapted charts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.SmallCurvature

/-!
# The fourth power of the curvature in adapted charts

Let the energy of a connection be small on a ball in an adapted chart, and let the self-dual
curvature be bounded up to a small multiple of the curvature.  Then the curvature is bounded in `L⁴`
on the ball with half the radius.

## Main result

* `FurtherProofs.PropertyP.exists_chart_eLpNorm_energyDensity_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **Small curvature is bounded in `L⁴`**, in adapted charts. -/
theorem exists_chart_eLpNorm_energyDensity_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ θ₀ ε₀ : ℝ, 0 < θ₀ ∧ 0 < ε₀ ∧ ∀ (p : E₄ → M) (r : M → E₄) (R₀ R Λ : ℝ),
      IsFrameChart he p r R₀ θ₀ → 0 < R → R < R₀ → ∃ K : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ],
        (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → (∀ i x, (A i x).re = 0) →
        ∫⁻ x in p '' ball 0 R, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
          ENNReal.ofReal ε₀ →
        (∀ x ∈ p '' ball 0 R, ∀ i,
          ‖selfDualCurvature he A i x‖ ≤ Λ + ε₀ * √(energyDensity he A x)) →
        eLpNorm (fun x => √(energyDensity he A x)) 4
          ((frameVolume e).restrict (p '' ball 0 (R / 2))) ≤ K := by
  obtain ⟨ε, hε, h⟩ := exists_forall_eLpNorm_curvature_four_le
  refine ⟨min (1 / 256) (√ε / 942), min (ε / 68) (√ε / 14), by positivity, by positivity,
    fun p r R₀ R Λ hp hR hRR => ?_⟩
  set θ₀ := min (1 / 256) (√ε / 942)
  set ε₀ := min (ε / 68) (√ε / 14)
  obtain ⟨C, hC⟩ := h R (4 * Λ) hR
  have hb : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  have hs : ball (0 : E₄) (R / 2) ⊆ ball 0 R₀ :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hb)
  refine ⟨2 * (2 * C), fun A hA hre hE hΛ => ?_⟩
  have h1 := hC (formPullback he p A) 0
    ((contDiffOn_formPullback isOpen_ball hp.contMDiffOn hA).mono hb)
    (fun x _ => re_formPullback hre)
    ((hp.integral_sum_norm_formCurvature_sq_le (min_le_left _ _) measurableSet_ball
      (ball_subset_closedBall.trans hb) hA (by positivity) hE).trans ?_) fun x hx => ?_
  · have hm : AEMeasurable p (volume.restrict (ball (0 : E₄) (R / 2))) :=
      (hp.contMDiffOn.continuousOn.mono hs).aemeasurable measurableSet_ball
    have hc : Continuous fun x => √(energyDensity he A x) :=
      (continuous_energyDensity he hA).sqrt
    calc eLpNorm (fun x => √(energyDensity he A x)) 4
          ((frameVolume e).restrict (p '' ball 0 (R / 2)))
        ≤ eLpNorm (fun x => √(energyDensity he A x)) 4
            ((2 : ℝ≥0∞) • (volume.restrict (ball (0 : E₄) (R / 2))).map p) :=
          eLpNorm_mono_measure _ (hp.restrict_image_le measurableSet_ball hs).1
      _ ≤ 2 * eLpNorm (fun y => √(energyDensity he A (p y))) 4
            (volume.restrict (ball (0 : E₄) (R / 2))) := by
          rw [eLpNorm_smul_measure_of_ne_top (by simp), eLpNorm_map_measure
            hc.aestronglyMeasurable hm, smul_eq_mul]
          gcongr
          · exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
              (ENNReal.rpow_one 2)
          · rfl
      _ ≤ 2 * (2 * C) := by
          gcongr
          refine (eLpNorm_mono_ae_real (g := fun y => 2 * √(curvatureSq (formPullback he p A) y))
            (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)).trans ?_
          · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq zero_le_two,
              ← Real.sqrt_mul (by positivity)]
            refine Real.sqrt_le_sqrt ((hp.energyDensity_le (min_le_left _ _) (hs hy) hA).trans_eq
              ?_)
            norm_num
            rfl
          · refine (eLpNorm_const_smul (2 : ℝ) (fun y => √(curvatureSq (formPullback he p A) y)) 4
              _).trans_le ?_
            gcongr
            simp [enorm]
  · have := min_le_left (ε / 68) (√ε / 14)
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  · refine (hp.selfDualSq_le (min_le_left _ _) (hb (ball_subset_closedBall hx)) hA
      (hΛ _ (mem_image_of_mem p hx))).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ?_ (curvatureSq_nonneg _ _)))
    have h1 : (7 * ε₀) ^ 2 ≤ ε / 4 := by
      have h2 : 7 * ε₀ ≤ √ε / 2 := by linarith [min_le_right (ε / 68) (√ε / 14)]
      calc _ ≤ (√ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = ε / 4 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    have h2 : (471 * θ₀) ^ 2 ≤ ε / 4 := by
      have h2 : 471 * θ₀ ≤ √ε / 2 := by linarith [min_le_right (1 / 256) (√ε / 942)]
      calc _ ≤ (√ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = ε / 4 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    linarith

end FurtherProofs.PropertyP
