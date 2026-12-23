/-
Gauges on shells for connection forms with small curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Filling

/-!
# Gauges on shells

A connection form with small curvature on a shell about the origin, whose self-dual part is bounded
there, is small in `L⁵` in a gauge on a thinner shell.

## Main results

* `FurtherProofs.PropertyP.exists_gauge_thinShell`: in a fixed scale.
* `FurtherProofs.PropertyP.exists_gauge_shell_of_curvature`: on shells of any radius.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}

/-- The size of a form in gauges on the five balls, in `L⁵`. -/
theorem eLpNorm_vertexSize_le {u : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {K : ℝ≥0∞}
    (hu : ∀ i, ContinuousOn (Local.gaugeForm (u i) A) (vertexBall i))
    (hK : ∀ i, ∫⁻ x in vertexBall i, ‖Local.gaugeForm (u i) A x‖ₑ ^ 5 ≤ K) :
    AEStronglyMeasurable (vertexSize A u) volume ∧
      eLpNorm (vertexSize A u) 5 volume ≤ 5 * K ^ (1 / 5 : ℝ) := by
  set s : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ := fun i =>
    (vertexBall i).indicator fun x => ‖Local.gaugeForm (u i) A x‖ with hs
  have hsm (i) : AEStronglyMeasurable (s i) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).2
      ((hu i).norm.aestronglyMeasurable measurableSet_ball)
  have hs5 (i) : eLpNorm (s i) 5 volume ≤ K ^ (1 / 5 : ℝ) := by
    simp only [hs]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (s := vertexBall i) measurableSet_ball, eLpNorm_norm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_ofNat]
    exact ENNReal.rpow_le_rpow (hK i) (by norm_num)
  have h1 : vertexSize A u = ∑ i, s i := by
    ext x
    simp [hs, vertexSize]
  rw [h1]
  exact ⟨Finset.aestronglyMeasurable_sum _ fun i _ => hsm i,
    (eLpNorm_sum_le (fun i _ => hsm i) (by norm_num)).trans
      ((Finset.sum_le_sum fun i _ => hs5 i).trans_eq (by simp))⟩

/-- **Gauges on the shell** for a form with small curvature and bounded self-dual part. -/
theorem exists_gauge_thinShell : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {Λ E : ℝ},
    (∀ x, 1 / 1000 < ‖x‖ → ‖x‖ < 2 → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ E → E ≤ ε → Λ ^ 2 ≤ ε →
    ∫⁻ x in {x | 1 / 1000 < ‖x‖ ∧ ‖x‖ < 2}, ENNReal.ofReal (curvatureSq A x) ≤ ENNReal.ofReal E →
    (∀ x, 1 / 1000 < ‖x‖ → ‖x‖ < 2 → selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiffOn ℝ ∞ v thinShell ∧
      (∀ x ∈ thinShell, ‖v x‖ = 1) ∧
        eLpNorm (Local.gaugeForm v A) 5 (volume.restrict thinShell) ≤
          ENNReal.ofReal (C * √(E + Λ ^ 2)) := by
  obtain ⟨C₁, κ, hC₁, hκ, hmain⟩ := exists_gauge_on_shell
  obtain ⟨ε₁, C₂, hε₁, hC₂, hgauge⟩ := exists_vertexGauge
  set ε := min ε₁ (κ ^ 2 / (2 * C₂ ^ 2)) with hε
  refine ⟨ε, C₁ * (C₂ + 5 * C₂ ^ (1 / 5 : ℝ)), by positivity, by positivity, ?_⟩
  intro A Λ E hA hE0 hE hΛ hcurv hsd
  set Q := E + Λ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hK : C₂ * √Q ≤ κ := by
    rw [← abs_of_pos hκ, ← abs_of_nonneg (a := C₂ * √Q) (by positivity), ← sq_le_sq, mul_pow,
      Real.sq_sqrt hQ0]
    have h1 : ε ≤ κ ^ 2 / (2 * C₂ ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_nonneg C₂]
  choose u hu hu5 using hgauge hA hE0 (hE.trans (min_le_left _ _)) hcurv fun x h1 h2 =>
    (hsd x h1 h2).trans (by
      gcongr
      · exact curvatureSq_nonneg A x
      · exact min_le_left _ _)
  have hball {i} {x} (hx : x ∈ vertexBall i) := hA x (norm_of_mem_vertexBall hx).2
    (mem_ball_zero_iff.1 (norm_of_mem_vertexBall hx).1)
  obtain ⟨v, hv, hv1, hvD⟩ := hmain
    (fun i x hx => (hball hx).1.continuousAt.continuousWithinAt) (fun i x hx => (hball hx).2)
    (by positivity) hK hu
  refine ⟨v, hv, hv1, ?_⟩
  obtain ⟨hm, h5⟩ := eLpNorm_vertexSize_le (A := A) (u := u) (fun i x hx =>
    (Local.contDiffAt_gaugeForm (n := ∞) (((hu i).contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hx)).of_le (by simp)) (norm_ne_zero_iff.1 (by
        simp [(hu i).norm_eq_one x hx])) (hball hx).1).continuousAt.continuousWithinAt) hu5
  have hpt (x) (hx : x ∈ thinShell) :
      ‖Local.gaugeForm v A x‖ ≤ C₁ * ‖C₂ * √Q + vertexSize A u x‖ := by
    rw [norm_gaugeForm (hv1 x hx)]
    refine (hvD x hx).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC₁.le))
    rw [vertexSize]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ vertexBall i
    · rw [indicator_of_mem hi, indicator_of_mem hi, norm_gaugeForm ((hu i).norm_eq_one x hi)]
    · rw [indicator_of_notMem hi, indicator_of_notMem hi]
  calc _ ≤ ENNReal.ofReal C₁ * eLpNorm (fun x => C₂ * √Q + vertexSize A u x) 5
          (volume.restrict thinShell) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (ae_restrict_of_forall_mem isOpen_thinShell.measurableSet hpt) 5
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * √Q) +
          5 * ENNReal.ofReal (C₂ * Q ^ (5 / 2 : ℝ)) ^ (1 / 5 : ℝ)) := by
        gcongr
        refine (eLpNorm_add_le aestronglyMeasurable_const hm.restrict (by norm_num)).trans
          (add_le_add ?_ ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h5))
        rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Real.enorm_of_nonneg
          (by positivity), Measure.restrict_apply_univ]
        exact mul_le_of_le_one_right' (ENNReal.rpow_le_one volume_thinShell_le (by positivity))
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.mul_rpow hC₂.le (by positivity), ← Real.rpow_mul hQ0, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hC₁.le]
        congr 1
        rw [show (5 / 2 * (1 / 5) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring

/-- **Gauges on shells** of any radius. -/
theorem exists_gauge_shell_of_curvature : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {ρ Λ E : ℝ}, 0 < ρ →
    (∀ x, ρ / 250 < ‖x‖ → ‖x‖ < 8 * ρ → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ E → E ≤ ε → Λ ^ 2 * ρ ^ 4 ≤ ε →
    ∫⁻ x in {x | ρ / 250 < ‖x‖ ∧ ‖x‖ < 8 * ρ}, ENNReal.ofReal (curvatureSq A x) ≤
      ENNReal.ofReal E →
    (∀ x, ρ / 250 < ‖x‖ → ‖x‖ < 8 * ρ → selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ],
      (∀ x, ρ / 2 < ‖x‖ → ‖x‖ < 5 * ρ / 6 → ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
        eLpNorm (Local.gaugeForm v A) 5
          (volume.restrict {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6}) ≤
            ENNReal.ofReal (C * √(E + Λ ^ 2 * ρ ^ 4) * ρ ^ (-(1 / 5) : ℝ)) := by
  obtain ⟨ε, C, hε, hC, hmain⟩ := exists_gauge_thinShell
  refine ⟨ε / 256, 16 * C, by positivity, by positivity, ?_⟩
  intro A ρ Λ E hρ hA hE0 hE hΛ hcurv hsd
  set s := 4 * ρ with hs
  have hs0 : 0 < s := by positivity
  have hn (y : EuclideanSpace ℝ (Fin 4)) : ‖(0 : EuclideanSpace ℝ (Fin 4)) + s • y‖ = s * ‖y‖ := by
    rw [zero_add, norm_smul, Real.norm_of_nonneg hs0.le]
  have hy1 {y : EuclideanSpace ℝ (Fin 4)} (h : 1 / 1000 < ‖y‖) : ρ / 250 < ‖0 + s • y‖ := by
    rw [hn]
    have := mul_lt_mul_of_pos_left h hs0
    linarith
  have hy2 {y : EuclideanSpace ℝ (Fin 4)} (h : ‖y‖ < 2) : ‖0 + s • y‖ < 8 * ρ := by
    rw [hn]
    have := mul_lt_mul_of_pos_left h hs0
    linarith
  have hAy {y : EuclideanSpace ℝ (Fin 4)} (h : 1 / 1000 < ‖y‖) (h' : ‖y‖ < 2) :
      DifferentiableAt ℝ A (0 + s • y) := (hA _ (hy1 h) (hy2 h')).1.differentiableAt (by simp)
  have hcurv' : ∫⁻ y in {y | 1 / 1000 < ‖y‖ ∧ ‖y‖ < 2},
      ENNReal.ofReal (curvatureSq (rescale 0 s A) y) ≤ ENNReal.ofReal E := by
    refine le_trans ?_ hcurv
    rw [setLIntegral_eq_rescale 0 hs0 {x | ρ / 250 < ‖x‖ ∧ ‖x‖ < 8 * ρ},
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : {y | 1 / 1000 < ‖y‖ ∧ ‖y‖ < 2} ⊆ (fun y => (0 : EuclideanSpace ℝ (Fin 4)) + s • y)
        ⁻¹' {x | ρ / 250 < ‖x‖ ∧ ‖x‖ < 8 * ρ} := fun y hy => ⟨hy1 hy.1, hy2 hy.2⟩
    refine (setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)) fun y hy => ?_).trans
      (lintegral_mono_set hsub)
    rw [curvatureSq_rescale (hAy hy.1 hy.2), ENNReal.ofReal_mul (by positivity)]
  obtain ⟨v, hv, hv1, hv5⟩ := hmain (A := rescale 0 s A) (Λ := Λ * s ^ 2) (E := E)
    (fun y h h' => ⟨contDiffAt_rescale (hA _ (hy1 h) (hy2 h')).1, fun w => by
      rw [rescale, smul_apply, Quaternion.re_smul, (hA _ (hy1 h) (hy2 h')).2, smul_zero]⟩) hE0
    (by linarith) (by rw [hs]; linarith) hcurv' fun y h h' => by
      rw [selfDualSq_rescale (hAy h h'), curvatureSq_rescale (hAy h h')]
      have h2 := mul_le_mul_of_nonneg_left (hsd _ (hy1 h) (hy2 h')) (by positivity : 0 ≤ s ^ 4)
      have h3 : 0 ≤ s ^ 4 * (ε * curvatureSq A (0 + s • y)) :=
        mul_nonneg (by positivity) (mul_nonneg hε.le (curvatureSq_nonneg _ _))
      linarith
  have hmem {x : EuclideanSpace ℝ (Fin 4)} (h : ρ / 2 < ‖x‖) (h' : ‖x‖ < 5 * ρ / 6) :
      unscale 0 s x ∈ thinShell := by
    rw [← add_smul_unscale (c := 0) hs0.ne' x, hn] at h h'
    constructor
    · refine lt_of_mul_lt_mul_left (a := s) ?_ hs0.le
      linarith
    · refine lt_of_mul_lt_mul_left (a := s) ?_ hs0.le
      linarith
  have hvs {x : EuclideanSpace ℝ (Fin 4)} (h : ρ / 2 < ‖x‖) (h' : ‖x‖ < 5 * ρ / 6) :
      ContDiffAt ℝ ∞ (v ∘ unscale 0 s) x :=
    (hv.contDiffAt (isOpen_thinShell.mem_nhds (hmem h h'))).comp x contDiff_unscale.contDiffAt
  have hpre : (fun y => (0 : EuclideanSpace ℝ (Fin 4)) + s • y) ⁻¹'
      {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6} = thinShell := by
    ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · simpa only [unscale_add_smul hs0.ne'] using hmem hy.1 hy.2
    · have h1 := mul_lt_mul_of_pos_left hy.1 hs0
      have h2 := mul_lt_mul_of_pos_left hy.2 hs0
      constructor <;> rw [hn] <;> linarith
  refine ⟨v ∘ unscale 0 s, fun x h h' => ⟨hvs h h', hv1 _ (hmem h h')⟩, ?_⟩
  rw [eLpNorm_eq_rescale 0 hs0, hpre]
  have h1 (y) (hy : y ∈ thinShell) : Local.gaugeForm (v ∘ unscale 0 s) A (0 + s • y) =
      s⁻¹ • Local.gaugeForm v (rescale 0 s A) y := by
    have hy' : 0 + s • y ∈ {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6} := by
      rwa [← hpre] at hy
    have h2 := gaugeForm_rescale (A := A) ((hvs hy'.1 hy'.2).differentiableAt (by simp))
    simp only [Function.comp_apply, unscale_add_smul hs0.ne'] at h2
    rw [h2, rescale, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem isOpen_thinShell.measurableSet h1)]
  have h0 : eLpNorm (fun y => s⁻¹ • Local.gaugeForm v (rescale 0 s A) y) 5
      (volume.restrict thinShell) ≤ ENNReal.ofReal (s⁻¹ * (C * √(E + (Λ * s ^ 2) ^ 2))) := by
    refine (eLpNorm_const_smul_le (c := s⁻¹) (f := Local.gaugeForm v (rescale 0 s A))).trans ?_
    rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
  refine (mul_le_mul_right h0 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : √(E + (Λ * s ^ 2) ^ 2) ≤ 16 * √(E + Λ ^ 2 * ρ ^ 4) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow 16, Real.sq_sqrt (by positivity), hs]
    linarith
  have h3 : s ^ (4 / (5 : ℝ≥0∞).toReal) * s⁻¹ ≤ ρ ^ (-(1 / 5) : ℝ) := by
    rw [ENNReal.toReal_ofNat, ← Real.rpow_neg_one, ← Real.rpow_add hs0]
    norm_num
    exact Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by norm_num)
  have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hC.le) (by positivity) (by positivity)
  linarith

end FurtherProofs.PropertyP
