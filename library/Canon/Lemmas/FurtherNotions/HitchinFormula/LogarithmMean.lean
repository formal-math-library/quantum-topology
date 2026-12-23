/-
The average of the logarithms of holomorphic functions without zeros.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The average of logarithms of holomorphic functions

The logarithm of the norm of a holomorphic function without zeros is its own mean over balls.  So
the integral of a family of such logarithms is smooth as soon as it exists.

## Main results

* `FurtherNotions.HitchinFormula.contDiffAt_integral_log_norm`
-/

open Complex Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Real

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

section Mean

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- Rotations of a complex vector space preserve the volume. -/
theorem measurePreserving_smul {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun t : E => c • t) ν ν := by
  have h1 : LinearMap.det ((c • LinearMap.id : E →ₗ[ℂ] E).restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    simp [Complex.normSq_eq_norm_sq, hc]
  refine ⟨(continuous_const_smul c).measurable, ?_⟩
  have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar ν
    (f := (c • LinearMap.id : E →ₗ[ℂ] E).restrictScalars ℝ) (by rw [h1]; exact one_ne_zero)
  rw [h1, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h2
  exact h2

/-- **The mean value property** for the logarithm of a holomorphic function without zeros and a
weight that does not change under rotations. -/
theorem setIntegral_log_norm_mul {f : E → ℂ} {x : E} {r s : ℝ} (hs : s < r)
    (hf : DifferentiableOn ℂ f (ball x r)) (h0 : ∀ z ∈ ball x r, f z ≠ 0) {H : E → ℝ}
    (hH : Continuous H) (hc : ∀ c : ℂ, ‖c‖ = 1 → ∀ t, H (c • t) = H t) :
    ∫ t in closedBall (0 : E) s, Real.log ‖f (x + t)‖ * H t ∂ν =
      Real.log ‖f x‖ * ∫ t in closedBall (0 : E) s, H t ∂ν := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hball : ∀ t ∈ closedBall (0 : E) s, ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • t ∈ ball x r := by
    intro t ht z hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact ((mul_le_of_le_one_left (norm_nonneg t) hz).trans
      (mem_closedBall_zero_iff.1 ht)).trans_lt hs
  have hu : ContinuousOn (fun z => Real.log ‖f z‖) (ball x r) :=
    hf.continuousOn.norm.log fun z hz => norm_ne_zero_iff.2 (h0 z hz)
  -- the means over the circles
  have h1 : ∀ t ∈ closedBall (0 : E) s, ∫ θ in (0 : ℝ)..2 * π,
      Real.log ‖f (x + Complex.exp (θ * I) • t)‖ * H t = 2 * π * (Real.log ‖f x‖ * H t) := by
    intro t ht
    have hU : IsOpen ((fun z : ℂ => x + z • t) ⁻¹' ball x r) := isOpen_ball.preimage (by fun_prop)
    have hd : DifferentiableOn ℂ (fun z : ℂ => f (x + z • t))
      ((fun z : ℂ => x + z • t) ⁻¹' ball x r) := hf.comp (by fun_prop) fun z hz => hz
    have h := AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (R := 1) (c := 0)
      ((hd.analyticOnNhd hU).mono fun z hz => hball t ht z (by simpa using hz))
      fun z hz => h0 _ (hball t ht z (by simpa using hz))
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at h
    simp only [circleMap, ofReal_one, one_mul, zero_add, zero_smul, add_zero] at h
    rw [intervalIntegral.integral_mul_const, h, mul_assoc]
  -- the integral over the ball does not change under the rotations
  have h2 : ∀ θ : ℝ, ∫ t in closedBall (0 : E) s,
      Real.log ‖f (x + Complex.exp (θ * I) • t)‖ * H t ∂ν =
        ∫ t in closedBall (0 : E) s, Real.log ‖f (x + t)‖ * H t ∂ν := fun θ => by
    have hn := Complex.norm_exp_ofReal_mul_I θ
    have h := (measurePreserving_smul (ν := ν) hn).setIntegral_preimage_emb
      (Homeomorph.smulOfNeZero _ (Complex.exp_ne_zero (θ * I))).measurableEmbedding
        (fun t => Real.log ‖f (x + t)‖ * H t) (closedBall 0 s)
    have h3 : (fun t : E => Complex.exp (θ * I) • t) ⁻¹' closedBall 0 s = closedBall 0 s := by
      ext t
      simp [norm_smul, hn]
    rw [h3] at h
    simpa only [hc _ hn] using h
  have h3 : Integrable (uncurry fun (θ : ℝ) (t : E) =>
      Real.log ‖f (x + Complex.exp (θ * I) • t)‖ * H t)
      ((volume.restrict (uIoc 0 (2 * π))).prod (ν.restrict (closedBall 0 s))) := by
    rw [Measure.prod_restrict]
    have h4 : ContinuousOn (uncurry fun (θ : ℝ) (t : E) =>
        Real.log ‖f (x + Complex.exp (θ * I) • t)‖ * H t) (uIcc 0 (2 * π) ×ˢ closedBall 0 s) :=
      (hu.comp (f := fun q : ℝ × E => x + Complex.exp (q.1 * I) • q.2) (by fun_prop) fun q hq =>
        hball _ hq.2 _ (Complex.norm_exp_ofReal_mul_I _).le).mul
          (hH.comp continuous_snd).continuousOn
    exact (h4.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall 0 s))).mono_set
      (prod_mono_left uIoc_subset_uIcc)
  have h4 := intervalIntegral_integral_swap h3
  simp only [h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h4
  rw [setIntegral_congr_fun measurableSet_closedBall h1, integral_const_mul,
    integral_const_mul] at h4
  exact mul_left_cancel₀ Real.two_pi_pos.ne' h4

end Mean

section Family

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [SFinite μ] {F : X → E → ℂ} {ξ₀ : E} {R : ℝ}
  (hc : ContinuousOn (uncurry F) (univ ×ˢ ball ξ₀ R))
  (hd : ∀ x, DifferentiableOn ℂ (F x) (ball ξ₀ R)) (h0 : ∀ x, ∀ ξ ∈ ball ξ₀ R, F x ξ ≠ 0)
  (hi : Integrable (fun x => Real.log ‖F x ξ₀‖) μ) {K : ℝ≥0}
  (hK : ∀ ξ ∈ ball ξ₀ R, ∫⁻ x, ENNReal.ofReal (Real.log ‖F x ξ‖) ∂μ ≤ K)
include hc hd h0 hi hK

/-- The logarithms are integrable in the parameter and the point together. -/
theorem integrable_log_norm [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    {s : ℝ} (hs : s < R) : Integrable (uncurry fun x t => Real.log ‖F x (ξ₀ + t)‖)
      (μ.prod (ν.restrict (closedBall 0 s))) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hball : ∀ t ∈ closedBall (0 : E) s, ξ₀ + t ∈ ball ξ₀ R := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 ht).trans_lt hs
  have h1 : ContinuousOn (uncurry fun x t => Real.log ‖F x (ξ₀ + t)‖) (univ ×ˢ closedBall 0 s) := by
    refine ((hc.comp (f := fun q : X × E => (q.1, ξ₀ + q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hball _ hq.2⟩).norm).log fun q hq => ?_
    exact norm_ne_zero_iff.2 (h0 _ _ (hball _ hq.2))
  have h2 : AEStronglyMeasurable (uncurry fun x t => Real.log ‖F x (ξ₀ + t)‖)
      (μ.prod (ν.restrict (closedBall 0 s))) := by
    have h3 := h1.aestronglyMeasurable (μ := μ.prod ν)
      (MeasurableSet.univ.prod measurableSet_closedBall)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h3
  have h3 : ∀ x, ContinuousOn (fun t => Real.log ‖F x (ξ₀ + t)‖) (closedBall 0 s) := fun x =>
    h1.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩
  -- the negative part by the value at the centre
  have h4 : ∀ x, ∫⁻ t in closedBall (0 : E) s, ‖Real.log ‖F x (ξ₀ + t)‖‖ₑ ∂ν ≤
      2 * (∫⁻ t in closedBall (0 : E) s, ENNReal.ofReal (Real.log ‖F x (ξ₀ + t)‖) ∂ν) +
        ν (closedBall 0 s) * ‖Real.log ‖F x ξ₀‖‖ₑ := fun x => by
    have h5 := (h3 x).integrableOn_compact (μ := ν) (isCompact_closedBall 0 s)
    have h6 := setIntegral_log_norm_mul (ν := ν) hs (hd x) (h0 x) (H := fun _ => 1) continuous_const
      fun _ _ _ => rfl
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h6
    have h7 : ∫ t in closedBall (0 : E) s, ‖Real.log ‖F x (ξ₀ + t)‖‖ ∂ν =
        2 * (∫ t in closedBall (0 : E) s, max (Real.log ‖F x (ξ₀ + t)‖) 0 ∂ν) -
          ν.real (closedBall 0 s) * Real.log ‖F x ξ₀‖ := by
      rw [mul_comm (ν.real _), ← h6, ← integral_const_mul,
        ← integral_sub (h5.pos_part.const_mul 2) h5]
      refine integral_congr_ae (.of_forall fun t => ?_)
      rcases le_total (Real.log ‖F x (ξ₀ + t)‖) 0 with h | h
      · simp [h, abs_of_nonpos h]
      · simp [h, abs_of_nonneg h, two_mul]
    have h8 : ENNReal.ofReal (∫ t in closedBall (0 : E) s, max (Real.log ‖F x (ξ₀ + t)‖) 0 ∂ν) =
        ∫⁻ t in closedBall (0 : E) s, ENNReal.ofReal (Real.log ‖F x (ξ₀ + t)‖) ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal h5.pos_part (.of_forall fun t => le_max_right _ _)]
      simp
    rw [← ofReal_integral_norm_eq_lintegral_enorm h5, h7, ← h8]
    refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left (neg_abs_le _) _)).trans ?_
    rw [sub_neg_eq_add]
    refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, abs_mul,
      abs_of_nonneg measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal measure_closedBall_lt_top.ne, Real.enorm_eq_ofReal_abs]
  refine ⟨h2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ h2.enorm]
  refine (lintegral_mono h4).trans_lt ?_
  have h5 : AEMeasurable (uncurry fun x t => ENNReal.ofReal (Real.log ‖F x (ξ₀ + t)‖))
    (μ.prod (ν.restrict (closedBall 0 s))) := h2.aemeasurable.ennreal_ofReal
  rw [lintegral_add_right' _ (hi.1.enorm.const_mul _), lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ measure_closedBall_lt_top.ne, lintegral_lintegral_swap h5]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_,
    ENNReal.mul_lt_top measure_closedBall_lt_top hi.2⟩
  refine (setLIntegral_mono' measurableSet_closedBall fun t ht => hK _ (hball t ht)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top

/-- **The average of the logarithms of holomorphic functions without zeros** is smooth. -/
theorem contDiffAt_integral_log_norm (hR : 0 < R) :
    ContDiffAt ℝ ∞ (fun ξ => ∫ x, Real.log ‖F x ξ‖ ∂μ) ξ₀ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let ν : Measure E := Measure.addHaar
  -- a smooth weight that does not change under rotations
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ > 0, ∀ t, ‖e t‖ < δ → ‖t‖ ≤ R / 4 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (e.symm.continuous.continuousAt (x := 0)) (R / 4)
      (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := h (x := e t) (by rwa [dist_zero_right])
    rw [map_zero, dist_zero_right, e.symm_apply_apply] at h1
    exact h1.le
  set H : E → ℝ := fun t => expNegInvGlue (δ ^ 2 - ‖e t‖ ^ 2) with hHdef
  have hH : ContDiff ℝ ∞ H := expNegInvGlue.contDiff.comp (contDiff_const.sub
    ((contDiff_norm_sq ℂ).comp (e.contDiff.restrict_scalars ℝ)))
  have hHc : ∀ c : ℂ, ‖c‖ = 1 → ∀ t, H (c • t) = H t := fun c hc t => by
    simp [H, norm_smul, hc]
  have hH0 : ∀ t, t ∉ closedBall (0 : E) (R / 4) → H t = 0 := fun t ht =>
    expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hδ.le (not_lt.1 fun h =>
      ht (mem_closedBall_zero_iff.2 (hδR t h))) 2))
  have hHs : HasCompactSupport H := .intro (isCompact_closedBall 0 (R / 4)) fun t ht => hH0 t ht
  have hHp : 0 < ∫ t in closedBall (0 : E) (R / 4), H t ∂ν := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hH0]
    exact hH.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hHs
      (fun t => expNegInvGlue.nonneg _) (x := 0) (expNegInvGlue.pos_of_pos (by
        simpa using pow_pos hδ 2)).ne'
  have hi' := integrable_log_norm hc hd h0 hi hK (ν := ν) (s := R / 2) (by linarith)
  set G : E → ℝ := (closedBall 0 (R / 2)).indicator fun t => ∫ x, Real.log ‖F x (ξ₀ + t)‖ ∂μ
  have hG : LocallyIntegrable G ν := ((integrable_indicator_iff measurableSet_closedBall).2
    hi'.integral_prod_right).locallyIntegrable
  have key : ∀ᶠ ξ in 𝓝 ξ₀, (∫ x, Real.log ‖F x ξ‖ ∂μ) * ∫ t in closedBall (0 : E) (R / 4), H t ∂ν =
      (convolution G H (ContinuousLinearMap.mul ℝ ℝ) ν) (ξ - ξ₀) := by
    filter_upwards [ball_mem_nhds ξ₀ (show 0 < R / 4 by positivity)] with ξ hξ
    have h1 : ∀ x, Real.log ‖F x ξ‖ * ∫ t in closedBall (0 : E) (R / 4), H t ∂ν =
        ∫ t in closedBall (0 : E) (R / 2), Real.log ‖F x (ξ₀ + t)‖ * H (ξ - ξ₀ - t) ∂ν := by
      intro x
      have hsub : ball ξ (R / 2) ⊆ ball ξ₀ R := ball_subset_ball' (by
        linarith [mem_ball.1 hξ])
      rw [← setIntegral_log_norm_mul (r := R / 2) (by linarith) ((hd x).mono hsub)
        (fun z hz => h0 x z (hsub hz)) hH.continuous hHc,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hH0 t ht, mul_zero],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          rw [hH0 _ fun h => ht ?_, mul_zero]
          rw [mem_closedBall_zero_iff] at h ⊢
          have h2 := norm_sub_norm_le t (ξ - ξ₀)
          rw [norm_sub_rev t] at h2
          linarith [mem_ball_iff_norm.1 hξ],
        ← integral_sub_right_eq_self _ (ξ - ξ₀)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      beta_reduce
      rw [← hHc (-1) (by simp), neg_one_smul, neg_sub]
      congr 4
      abel
    have h2 : Integrable (uncurry fun x t => Real.log ‖F x (ξ₀ + t)‖ * H (ξ - ξ₀ - t))
        (μ.prod (ν.restrict (closedBall 0 (R / 2)))) := by
      obtain ⟨B, hB⟩ := hHs.exists_bound_of_continuous hH.continuous
      have h3 : Continuous fun q : X × E => H (ξ - ξ₀ - q.2) :=
        hH.continuous.comp (continuous_const.sub continuous_snd)
      exact hi'.mul_bdd h3.aestronglyMeasurable (.of_forall fun q => hB _)
    rw [← integral_mul_const]
    simp only [h1]
    rw [integral_integral_swap h2, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : E) (R / 2)
    · simp [G, ht, integral_mul_const]
    · simp [G, ht]
  have h1 : ContDiffAt ℝ ∞ (fun ξ => convolution G H (ContinuousLinearMap.mul ℝ ℝ) ν (ξ - ξ₀)) ξ₀ :=
    ((hHs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hG hH).comp
      (f := fun ξ => ξ - ξ₀) (by fun_prop)).contDiffAt
  refine (h1.div_const (∫ t in closedBall (0 : E) (R / 4), H t ∂ν)).congr_of_eventuallyEq
    (key.mono fun ξ hξ => eq_div_of_mul_eq hHp.ne' hξ)

end Family

end FurtherNotions.HitchinFormula

end
