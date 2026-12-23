/-
A quasiconformal homeomorphism with a classical derivative off the real line is a weak solution.
-/
import Canon.Lemmas.FloerAnalysis.LP.LineRemovable
import Canon.Lemmas.Kleinian.Uniformisation.Basic
import Canon.Lemmas.MeasurableRiemannMapping.Weak
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The real line is removable for homeomorphisms of bounded dilatation

A continuous injective map of the plane which is continuously differentiable off the real line,
with dilatation bounded away from one there, has square integrable derivative on compact sets: the
Jacobian controls the derivative, and its integral is the area of the image.  The line has no
area and the map does not jump across it, so the classical derivatives off the line are the weak
derivatives on the whole plane.

## Main result

* `Kleinian.Uniformisation.hasWeakWirtinger_of_isDilatationOn`
-/

open Complex Filter Function MeasureTheory Set Topology
open StableMappingClass.Moduli MeasurableRiemann FloerAnalysis.LP
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace Kleinian.Uniformisation

variable {μ f φ : ℂ → ℂ}

/-- Almost every point of the plane lies off the real line. -/
theorem ae_mem_offLine : ∀ᵐ z : ℂ, z ∈ offLine := by
  rw [ae_iff]
  have h : {z : ℂ | z ∉ offLine} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
    ext z
    simp [offLine, Complex.measurableEquivRealProd_apply]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The derivatives of such a map are square integrable on compact sets. -/
theorem memLp_wirtinger_of_isDilatationOn {k : ℝ} (hf : Continuous f) (hinj : Injective f)
    (hd : IsDilatationOn μ f offLine) (hk : k < 1) (hμ : ∀ z ∈ offLine, ‖μ z‖ ≤ k) {K : Set ℂ}
    (hK : IsCompact K) :
    MemLp (wirtinger f) 2 (volume.restrict K) ∧ MemLp (wirtingerBar f) 2 (volume.restrict K) := by
  have hm : Measurable (wirtinger f) ∧ Measurable (wirtingerBar f) := by
    have h : ∀ v, Measurable fun z => fderiv ℝ f z v := measurable_fderiv_apply_const ℝ f
    exact ⟨((h 1).sub (measurable_const.mul (h I))).div_const 2,
      ((h 1).add (measurable_const.mul (h I))).div_const 2⟩
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hμ I (by simp [offLine]))
  have hc : 0 < 1 - k ^ 2 := by nlinarith
  set S := K ∩ offLine with hS
  have hSm : MeasurableSet S := hK.measurableSet.inter isOpen_offLine.measurableSet
  have hbound : ∀ z ∈ S, ENNReal.ofReal (1 - k ^ 2) * ‖wirtinger f z‖ₑ ^ 2 ≤
      ENNReal.ofReal |(fderiv ℝ f z).det| := by
    intro z hz
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    rw [det_fderiv, normSq_eq_norm_sq, normSq_eq_norm_sq, hd.equation z hz.2, norm_mul, mul_pow]
    have h : ‖μ z‖ ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hμ z hz.2) 2
    nlinarith [sq_nonneg ‖wirtinger f z‖]
  have hint : ∫⁻ z in K, ‖wirtinger f z‖ₑ ^ 2 < ⊤ := by
    have hKS : (K : Set ℂ) =ᵐ[volume] S := by
      filter_upwards [ae_mem_offLine] with z hz
      exact propext ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
    rw [setLIntegral_congr hKS]
    have harea := lintegral_abs_det_fderiv_eq_addHaar_image volume hSm
      (fun z hz => (((hd.contDiffOn.contDiffAt (isOpen_offLine.mem_nhds hz.2)).differentiableAt
        one_ne_zero).hasFDerivAt).hasFDerivWithinAt) hinj.injOn
    have hlt : ∫⁻ z in S, ENNReal.ofReal (1 - k ^ 2) * ‖wirtinger f z‖ₑ ^ 2 < ⊤ := by
      refine (setLIntegral_mono' hSm hbound).trans_lt ?_
      rw [harea]
      exact (measure_mono (image_mono inter_subset_left)).trans_lt (hK.image hf).measure_lt_top
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlt
    exact (ENNReal.lt_top_of_mul_ne_top_right hlt.ne
      (ENNReal.ofReal_pos.2 hc).ne')
  have hp : MemLp (wirtinger f) 2 (volume.restrict K) := by
    refine ⟨hm.1.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
    simpa using hint
  refine ⟨hp, hp.of_le hm.2.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_of_ae ae_mem_offLine] with z hz
  rw [hd.equation z hz, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((hμ z hz).trans hk.le)

/-- Integration by parts against a test function which vanishes near the real line. -/
theorem integral_fderiv_mul_add_of_vanishing (hd : ContDiffOn ℝ 1 f offLine)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ offLine) (v : ℂ) :
    ∫ z, (fderiv ℝ f z v * φ z + f z * fderiv ℝ φ z v) = 0 := by
  have hout : ∀ z ∉ offLine, φ =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
  have hsmooth : ContDiff ℝ 1 fun z => f z * φ z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ offLine
    · exact (hd.contDiffAt (isOpen_offLine.mem_nhds hz)).mul
        (hφ.contDiffAt.of_le (by simp))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hout z hz] with w hw
      simp [hw]
  rw [← integral_fderiv_apply_eq_zero hsmooth hc.mul_left v]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ offLine
  · have h := (((hd.contDiffAt (isOpen_offLine.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt.fun_mul ((hφ.differentiable (by simp)) z).hasFDerivAt)
    simp only [h.fderiv, add_apply, smul_apply, smul_eq_mul]
    ring
  · have h1 : (fun w => f w * φ w) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hout z hz] with w hw
      simp [hw]
    have h2 := hout z hz
    simp only [h1.fderiv_eq, h2.fderiv_eq, h2.eq_of_nhds]
    simp

/-- A continuous map which is continuously differentiable off the real line with locally
integrable derivative integrates by parts on the whole plane. -/
theorem integral_mul_fderiv_eq_neg {v : ℂ} (hf : Continuous f)
    (hd : ContDiffOn ℝ 1 f offLine) (hg : LocallyIntegrable fun z => fderiv ℝ f z v)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, f z * fderiv ℝ φ z v = -∫ z, fderiv ℝ f z v * φ z := by
  set η : ℕ → ℂ → ℝ := fun n z => lineCutoff ((n + 1 : ℝ) * z.im) with hη
  set τ : ℕ → ℂ → ℝ := fun n z => (n + 1 : ℝ) * deriv lineCutoff ((n + 1) * z.im) with hτ
  set A : ℂ → ℂ := fun z => fderiv ℝ f z v * φ z with hA
  set B : ℂ → ℂ := fun z => f z * fderiv ℝ φ z v with hB
  set C : ℂ → ℂ := fun z => (f z * φ z) * v.im with hC
  have hηd : ∀ n, ContDiff ℝ ∞ (η n) := fun n =>
    contDiff_lineCutoff.comp (contDiff_const.mul Complex.imCLM.contDiff)
  have hτc : ∀ n, Continuous (τ n) := fun n => continuous_const.mul
    ((contDiff_lineCutoff.continuous_deriv (by simp)).comp
      (continuous_const.mul Complex.continuous_im))
  have hAi : Integrable A :=
    hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have hBi : Integrable B :=
    (hf.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hCc : Continuous C := (hf.mul hφ.continuous).mul continuous_const
  have hCs : HasCompactSupport C := hc.mul_left.mul_right
  have step : ∀ n : ℕ, (∫ z, η n z • A z) + ((∫ z, η n z • B z) + ∫ z, τ n z • C z) = 0 := by
    intro n
    have hψ : ContDiff ℝ ∞ fun z => η n z • φ z := (hηd n).smul hφ
    have hψs : tsupport (fun z => η n z • φ z) ⊆ offLine := by
      have h1 : tsupport (fun z => η n z • φ z) ⊆ {z : ℂ | 1 ≤ |(n + 1 : ℝ) * z.im|} := by
        refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.mul Complex.continuous_im)))
        have hne : η n z ≠ 0 := fun h => hz (by simp [h])
        by_contra h
        have h' : |(n + 1 : ℝ) * z.im| < 1 := not_le.1 h
        refine hne (Real.smoothTransition.zero_of_nonpos ?_)
        nlinarith [sq_abs ((n + 1 : ℝ) * z.im), abs_nonneg ((n + 1 : ℝ) * z.im)]
      intro z hz h0
      have h2 : (1 : ℝ) ≤ |(n + 1 : ℝ) * z.im| := h1 hz
      rw [h0] at h2
      norm_num at h2
    have hder : ∀ z, fderiv ℝ (fun z => η n z • φ z) z v =
        η n z • fderiv ℝ φ z v + (τ n z * v.im) • φ z := by
      intro z
      have h1 : HasFDerivAt (η n) (deriv lineCutoff ((n + 1 : ℝ) * z.im) •
          ((n + 1 : ℝ) • Complex.imCLM)) z :=
        ((contDiff_lineCutoff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
          (Complex.imCLM.hasFDerivAt.const_mul _)
      rw [(h1.fun_smul ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply,
        smul_eq_mul, hτ]
      congr 2
      ring
    have hψc : HasCompactSupport fun z => η n z • φ z :=
      hc.mono' fun z hz => subset_tsupport φ fun h => hz (by simp [h])
    have h := integral_fderiv_mul_add_of_vanishing hd hψ hψc hψs v
    have hA' : Integrable fun z => η n z • A z := by
      refine hAi.bdd_smul 1 (hηd n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      simp only [hη, lineCutoff, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (((n + 1 : ℝ) * z.im) ^ 2 - 1)],
        Real.smoothTransition.le_one _⟩
    have hB' : Integrable fun z => η n z • B z :=
      ((hηd n).continuous.smul (hf.mul ((hφ.continuous_fderiv (by simp)).clm_apply
        continuous_const))).integrable_of_hasCompactSupport
          ((hc.fderiv_apply (𝕜 := ℝ) v).mono' fun z hz =>
            subset_tsupport _ fun h => hz (by simp [h]))
    have hC' : Integrable fun z => τ n z • C z :=
      ((hτc n).smul hCc).integrable_of_hasCompactSupport
        (hCs.mono' fun z hz => subset_tsupport C fun h => hz (by simp [h]))
    rw [← integral_add hB' hC', ← integral_add (g := fun z => η n z • B z + τ n z • C z) hA'
      (hB'.add hC'), ← h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hder]
    simp only [hA, hB, hC, Complex.real_smul]
    push_cast
    ring
  have hlim : ∀ h : ℂ → ℂ, Integrable h →
      Tendsto (fun n : ℕ => ∫ z, η n z • h z) atTop (𝓝 (∫ z, h z)) := by
    intro h hh
    refine tendsto_integral_of_dominated_convergence (fun z => ‖h z‖)
      (fun n => (hηd n).continuous.aestronglyMeasurable.smul hh.1) hh.norm
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · simp only [hη, lineCutoff]
        linarith [Real.smoothTransition.nonneg (((n + 1 : ℝ) * z.im) ^ 2 - 1)]
      · exact Real.smoothTransition.le_one _
    · filter_upwards [ae_mem_offLine] with z hz
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |z.im|)
      filter_upwards [eventually_ge_atTop N] with n hnN
      have hz0 : 0 < |z.im| := abs_pos.2 hz
      have h2 : 2 ≤ |(n + 1 : ℝ) * z.im| := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        rw [div_lt_iff₀ hz0] at hN
        nlinarith
      have h1 : η n z = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs ((n + 1 : ℝ) * z.im)])
      rw [h1, one_smul]
  have hedge : Tendsto (fun n : ℕ => ∫ z, τ n z • C z) atTop (𝓝 0) := by
    let e : ℝ × ℝ ≃ₜ ℂ :=
      (Homeomorph.prodComm ℝ ℝ).trans Complex.equivRealProdCLM.symm.toHomeomorph
    have he : MeasurePreserving e volume volume :=
      Complex.volume_preserving_equiv_real_prod.symm.comp Measure.measurePreserving_swap
    have him : ∀ x : ℝ × ℝ, (e x).im = x.1 := fun x => by simp [e]
    refine (tendsto_integral_deriv_lineCutoff (G := C ∘ e) (hCc.comp e.continuous)
      (hCs.comp_homeomorph e)).congr fun n => ?_
    rw [← he.integral_comp e.measurableEmbedding (fun z => τ n z • C z)]
    simp only [hτ, him, comp_apply]
  have h0 := tendsto_nhds_unique ((hlim A hAi).add ((hlim B hBi).add hedge))
    (by simp only [step]; exact tendsto_const_nhds)
  rw [add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **A homeomorphism with bounded dilatation off the real line is a weak solution.**  A
continuous injective map of the plane with dilatation `μ` off the real line, `‖μ‖ ≤ k < 1` there,
has its classical Wirtinger derivatives as weak derivatives. -/
theorem hasWeakWirtinger_of_isDilatationOn {k : ℝ} (hf : Continuous f) (hinj : Injective f)
    (hd : IsDilatationOn μ f offLine) (hk : k < 1) (hμ : ∀ z ∈ offLine, ‖μ z‖ ≤ k) :
    HasWeakWirtinger f (wirtinger f) (wirtingerBar f) := by
  have hLp := fun K (hK : IsCompact K) => memLp_wirtinger_of_isDilatationOn hf hinj hd hk hμ hK
  have hloc : ∀ v, LocallyIntegrable fun z => fderiv ℝ f z v := fun v => by
    rw [MeasureTheory.locallyIntegrable_iff]
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine ((((hLp K hK).1.integrable one_le_two).mul_const v).add
      (((hLp K hK).2.integrable one_le_two).mul_const (conj v))).congr
      (Eventually.of_forall fun z => ?_)
    exact (fderiv_apply_eq f z v).symm
  refine ⟨fun K hK => (hLp K hK).1, fun K hK => (hLp K hK).2, fun φ hφ hc => ?_,
    fun φ hφ hc => ?_⟩
  all_goals
    have h : ∀ v, ∫ z, f z * fderiv ℝ φ z v = -∫ z, fderiv ℝ f z v * φ z := fun v =>
      integral_mul_fderiv_eq_neg hf hd.contDiffOn (hloc v) hφ hc
    have hB : ∀ v, Integrable fun z => f z * fderiv ℝ φ z v := fun v =>
      (hf.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
    have hA : ∀ v, Integrable fun z => fderiv ℝ f z v * φ z := fun v =>
      (hloc v).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    simp only [wirtinger, wirtingerBar]
  · calc _ = ((∫ z, f z * fderiv ℝ φ z 1) - I * ∫ z, f z * fderiv ℝ φ z I) / 2 := by
          rw [← integral_const_mul, ← integral_sub (hB 1) ((hB I).const_mul I), ← integral_div]
          exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = -(((∫ z, fderiv ℝ f z 1 * φ z) - I * ∫ z, fderiv ℝ f z I * φ z) / 2) := by
          rw [h, h]; ring
      _ = _ := by
          rw [← integral_const_mul, ← integral_sub (hA 1) ((hA I).const_mul I), ← integral_div]
          exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z => by ring))
  · calc _ = ((∫ z, f z * fderiv ℝ φ z 1) + I * ∫ z, f z * fderiv ℝ φ z I) / 2 := by
          rw [← integral_const_mul, ← integral_add (hB 1) ((hB I).const_mul I), ← integral_div]
          exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = -(((∫ z, fderiv ℝ f z 1 * φ z) + I * ∫ z, fderiv ℝ f z I * φ z) / 2) := by
          rw [h, h]; ring
      _ = _ := by
          rw [← integral_const_mul, ← integral_add (hA 1) ((hA I).const_mul I), ← integral_div]
          exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z => by ring))

end Kleinian.Uniformisation
