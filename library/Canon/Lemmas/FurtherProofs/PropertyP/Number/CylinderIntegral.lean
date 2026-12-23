/-
Integrals over the cylinder that depend holomorphically on a parameter.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Division
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Holomorphic integrals over a cylinder

Let `r` and `m` be functions of `z`, in the plane modulo `2 i`, and of a parameter `ξ`, which are
exponentially small at both ends.  If the derivative of `r` with respect to the conjugate of `ξ` is
the derivative of `m` with respect to the conjugate of `z`, then the integral of `r` over the
cylinder is holomorphic in `ξ`.

## Main results

* `FurtherProofs.PropertyP.differentiableOn_of_tendsto_dbar`: uniform limits of functions which
  are nearly holomorphic.
* `FurtherProofs.PropertyP.differentiableOn_integral_cylinder`: the integral.
-/

open Set Filter Topology MeasureTheory Complex
open scoped ContDiff Interval

noncomputable section

namespace FurtherProofs.PropertyP

/-- A uniform limit of functions whose derivatives with respect to the conjugate variable tend to
zero uniformly is holomorphic. -/
theorem differentiableOn_of_tendsto_dbar {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) U) (hG : TendstoUniformlyOn F G atTop U) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n, ∀ z ∈ U, ‖HolomorphicCurve.dbar (F n) z‖ ≤ ε n) :
    DifferentiableOn ℂ G U := by
  have hc : ∀ n, ContinuousOn (HolomorphicCurve.dbar (F n)) U := fun n => by
    have h1 := (hF n).continuousOn_fderiv_of_isOpen hU le_rfl
    exact (h1.clm_apply continuousOn_const).add ((h1.clm_apply continuousOn_const).const_smul I)
  have hG' : ContinuousOn G U := hG.continuousOn (Frequently.of_forall fun n => (hF n).continuousOn)
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw => ?_, hG'⟩
  have hx : ∀ t ∈ [[z.im, w.im]], MapsTo (fun x : ℝ => (x + t * I : ℂ)) [[z.re, w.re]] U :=
    fun t ht x hx => hzw ⟨by simpa using hx, by simpa using ht⟩
  have hy : ∀ s ∈ [[z.re, w.re]], MapsTo (fun y : ℝ => (s + y * I : ℂ)) [[z.im, w.im]] U :=
    fun s hs y hy => hzw ⟨by simpa using hs, by simpa using hy⟩
  have h1 : ∀ {a b : ℝ} {g : ℝ → ℂ}, Continuous g → MapsTo g [[a, b]] U →
      Tendsto (fun n => ∫ x in a..b, F n (g x)) atTop (𝓝 (∫ x in a..b, G (g x))) := by
    intro a b g hg hm
    refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun n => (hF n).continuousOn.comp hg.continuousOn hm) ?_
    exact (hG.comp g).mono hm
  have h2 : Tendsto (fun n => wedgeIntegral z w (F n) + wedgeIntegral w z (F n)) atTop
      (𝓝 (wedgeIntegral z w G + wedgeIntegral w z G)) := by
    simp only [wedgeIntegral]
    have e1 := h1 (a := z.re) (b := w.re) (by fun_prop) (hx z.im left_mem_uIcc)
    have e2 := h1 (a := z.im) (b := w.im) (by fun_prop) (hy w.re right_mem_uIcc)
    have e3 := h1 (a := w.re) (b := z.re) (by fun_prop)
      (uIcc_comm z.re w.re ▸ hx w.im right_mem_uIcc)
    have e4 := h1 (a := w.im) (b := z.im) (by fun_prop)
      (uIcc_comm z.im w.im ▸ hy z.re left_mem_uIcc)
    exact (e1.add (e2.const_smul I)).add (e3.add (e4.const_smul I))
  have h3 : Tendsto (fun n => wedgeIntegral z w (F n) + wedgeIntegral w z (F n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ε n * |w.im - z.im| * |w.re - z.re|) (fun n => ?_) ?_
    · rw [wedgeIntegral_add_wedgeIntegral_eq]
      have h4 : ∀ z, I • fderiv ℝ (F n) z 1 - fderiv ℝ (F n) z I =
          I * HolomorphicCurve.dbar (F n) z := fun z => by
        rw [HolomorphicCurve.dbar, smul_eq_mul, smul_eq_mul]
        linear_combination -(fderiv ℝ (F n) z I) * I_mul_I
      rw [integral_boundary_rect_of_differentiableOn_real (F n) z w
        (((hF n).differentiableOn one_ne_zero).mono hzw)]
      · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx' => ?_
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy' => ?_
        rw [h4, norm_mul, norm_I, one_mul]
        exact h n _ (hy x (uIoc_subset_uIcc hx') (uIoc_subset_uIcc hy'))
      · simp only [h4]
        exact ((continuousOn_const.mul (hc n)).mono hzw).integrableOn_compact
          (isCompact_uIcc.reProdIm isCompact_uIcc)
    · simpa using (hε.mul_const |w.im - z.im|).mul_const |w.re - z.re|
  exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique h2 h3)

/-- The integral over a rectangle. -/
theorem setIntegral_reProdIm {f : ℂ → ℂ} (hf : Continuous f) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) : ∫ z in Icc a b ×ℂ Icc c d, f z = ∫ x in a..b, ∫ y in c..d, f (x + y * I) := by
  have h1 : MeasurePreserving measurableEquivRealProd.symm :=
    volume_preserving_equiv_real_prod.symm _
  have h2 : measurableEquivRealProd.symm ⁻¹' (Icc a b ×ℂ Icc c d) = Icc a b ×ˢ Icc c d := rfl
  rw [← h1.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), h2]
  have h3 : Continuous fun q : ℝ × ℝ => f (measurableEquivRealProd.symm q) :=
    hf.comp equivRealProdCLM.symm.continuous
  refine (setIntegral_prod _ (h3.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))).trans ?_
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc, measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- The exponential function is integrable on the cylinder. -/
theorem integrableOn_exp_neg_abs_re {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z : ℂ => Real.exp (-(δ * |z.re|))) {z | z.im ∈ Ioc (-1 : ℝ) 1} := by
  have h1 : MeasurePreserving measurableEquivRealProd.symm :=
    volume_preserving_equiv_real_prod.symm _
  have h2 : measurableEquivRealProd.symm ⁻¹' {z | z.im ∈ Ioc (-1 : ℝ) 1} =
      univ ×ˢ Ioc (-1 : ℝ) 1 := (univ_prod).symm
  rw [← h1.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _), h2]
  have h5 := (FloerAnalysis.integrable_exp_neg_const_mul_abs hδ).restrict
    (s := univ) |>.mul_prod (integrable_const (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (1 : ℝ))
  rw [Measure.prod_restrict] at h5
  refine h5.congr (Eventually.of_forall fun q => ?_)
  simp [measurableEquivRealProd_symm_apply]

/-- The integral of a derivative over a part of the cylinder is an integral over its boundary. -/
theorem norm_setIntegral_dbar_le {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) (hp : ∀ z, m (z + 2 * I) = m z)
    {c r : ℝ} (hr : 0 ≤ r) (hc : ∀ z, |z.re| = r → ‖m z‖ ≤ c) :
    ‖∫ z in Icc (-r) r ×ℂ Icc (-1 : ℝ) 1, HolomorphicCurve.dbar m z‖ ≤ 4 * c := by
  have hd : Continuous (HolomorphicCurve.dbar m) := by
    have h1 := hm.continuous_fderiv (by simp)
    exact (h1.clm_apply continuous_const).add ((h1.clm_apply continuous_const).const_smul I)
  have h4 : ∀ z, I • fderiv ℝ m z 1 - fderiv ℝ m z I = I * HolomorphicCurve.dbar m z := fun z => by
    rw [HolomorphicCurve.dbar, smul_eq_mul, smul_eq_mul]
    linear_combination -(fderiv ℝ m z I) * I_mul_I
  have h1 := integral_boundary_rect_of_differentiableOn_real m ⟨-r, -1⟩ ⟨r, 1⟩
    (hm.differentiable (by simp)).differentiableOn (by
      simp only [h4]
      exact (continuous_const.mul hd).continuousOn.integrableOn_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc))
  have h2 : ∀ x : ℝ, m (x + (1 : ℝ) * I) = m (x + (-1 : ℝ) * I) := fun x => by
    rw [← hp (x + (-1 : ℝ) * I)]
    congr 1
    push_cast
    ring
  simp only [h2, sub_self, zero_add, h4, intervalIntegral.integral_const_mul] at h1
  have h5 := congrArg norm h1
  rw [norm_mul, norm_I, one_mul, ← smul_sub, norm_smul, norm_I, one_mul] at h5
  rw [setIntegral_reProdIm hd (by linarith) (by norm_num), ← h5]
  have h3 : ∀ s : ℝ, |s| = r → ‖∫ y in (-1 : ℝ)..1, m (s + y * I)‖ ≤ 2 * c := fun s hs => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun y _ =>
      hc _ (by simpa using hs)).trans_eq ?_
    norm_num
    ring
  refine (norm_sub_le _ _).trans ?_
  have h5 := h3 r (abs_of_nonneg hr)
  have h6 := h3 (-r) (by rw [abs_neg, abs_of_nonneg hr])
  linarith


/-- **The integral over the cylinder** is holomorphic in the parameter. -/
theorem differentiableOn_integral_cylinder {D : Set ℂ} (hD : IsOpen D) {r m : ℂ × ℂ → ℂ}
    (hr : ContDiffOn ℝ ∞ r (univ ×ˢ D)) (hm : ContDiffOn ℝ ∞ m (univ ×ˢ D))
    (hp : ∀ z, ∀ ξ ∈ D, m (z + 2 * I, ξ) = m (z, ξ)) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ z, ∀ ξ ∈ D, ‖r (z, ξ)‖ ≤ C * Real.exp (-(δ * |z.re|)) ∧
      ‖m (z, ξ)‖ ≤ C * Real.exp (-(δ * |z.re|)))
    (h : ∀ z, ∀ ξ ∈ D, HolomorphicCurve.dbar (fun ξ => r (z, ξ)) ξ =
      HolomorphicCurve.dbar (fun z => m (z, ξ)) z) :
    DifferentiableOn ℂ (fun ξ => ∫ z in {z | z.im ∈ Ioc (-1 : ℝ) 1}, r (z, ξ)) D := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · exact differentiableOn_empty
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 ξ₀ hξ₀).1
  set S : Set ℂ := {z | z.im ∈ Ioc (-1 : ℝ) 1} with hS
  have hSm : MeasurableSet S := measurableSet_Ioc.preimage measurable_im
  set K : ℕ → Set ℂ := fun n => Icc (-n : ℝ) n ×ℂ Icc (-1 : ℝ) 1 with hK
  have hKc : ∀ n, IsCompact (K n) := fun n => isCompact_Icc.reProdIm isCompact_Icc
  set e : ℂ → ℝ := fun z => Real.exp (-(δ * |z.re|)) with he
  have hei : IntegrableOn e S := integrableOn_exp_neg_abs_re hδ
  have hKS : ∀ n, (K n ∩ S : Set ℂ) =ᵐ[volume] K n := fun n => by
    have h1 := volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
      (Measure.set_prod_ae_eq (ae_eq_refl (Icc (-n : ℝ) n))
        (Ioc_ae_eq_Icc (a := (-1 : ℝ)) (b := 1)))
    refine (EventuallyEq.of_eq (Set.ext fun z => ?_)).trans h1
    simp only [hK, hS, mem_inter_iff, mem_reProdIm, mem_ofPred_eq, mem_preimage, mem_prod,
      measurableEquivRealProd_apply, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le, h.2.2⟩, h.2⟩⟩
  set ε : ℕ → ℝ := fun n => C * (∫ z in S \ K n, e z) + 4 * (C * Real.exp (-(δ * n))) with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_antitone (s := fun n => S \ K n) (f := e) (μ := volume)
      (fun n => hSm.diff (hKc n).measurableSet) (fun n k hnk => sdiff_subset_sdiff_right
        (reProdIm_subset_iff.2 (prod_mono (Icc_subset_Icc (by simpa using hnk) (by simpa using hnk))
          subset_rfl))) ⟨0, hei.mono_set sdiff_subset⟩
    have h2 : ⋂ n, S \ K n = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |z.re|
      have h3 := mem_iInter.1 hz n
      exact h3.2 ⟨abs_le.1 hn, Ioc_subset_Icc_self h3.1⟩
    rw [h2, setIntegral_empty] at h1
    have h3 : Tendsto (fun n : ℕ => Real.exp (-(δ * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    simpa using (h1.const_mul C).add ((h3.const_mul C).const_mul 4)
  have hε1 : ∀ n, 0 ≤ ∫ z in S \ K n, e z := fun n => integral_nonneg fun z => (Real.exp_pos _).le
  have hr' : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => r (q.2, q.1)) (D ×ˢ univ) :=
    hr.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨hq.2, hq.1⟩
  have hrc : ∀ ξ ∈ D, Continuous fun z => r (z, ξ) := fun ξ hξ =>
    continuousOn_univ.1 (hr.continuousOn.comp (by fun_prop) fun z _ => ⟨mem_univ _, hξ⟩)
  have hri : ∀ ξ ∈ D, IntegrableOn (fun z => r (z, ξ)) S := fun ξ hξ =>
    (hei.const_mul C).mono' (hrc ξ hξ).aestronglyMeasurable
      (Eventually.of_forall fun z => (hC z ξ hξ).1)
  have hF : ∀ n, ContDiffOn ℝ ∞ (fun ξ => ∫ z in K n, (1 : ℝ) • r (z, ξ)) D := fun n =>
    ParametricSetIntegral.contDiffOn_setIntegral hD uniqueDiffOn_univ (hKc n) (subset_univ _)
      continuousOn_const hr'
  refine differentiableOn_of_tendsto_dbar hD (fun n => (hF n).of_le (by simp)) ?_ hε0 ?_
  · refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    filter_upwards [hε0.eventually (gt_mem_nhds hη)] with n hn ξ hξ
    refine lt_of_le_of_lt ?_ hn
    simp only [one_smul]
    rw [dist_eq_norm, ← setIntegral_congr_set (hKS n), ← setIntegral_sdiff
      ((hKc n).measurableSet.inter hSm) (hri ξ hξ) inter_subset_right, sdiff_inter_self_eq_sdiff]
    refine (norm_integral_le_of_norm_le ((hei.mono_set sdiff_subset).const_mul C)
      (Eventually.of_forall fun z => (hC z ξ hξ).1)).trans ?_
    rw [integral_const_mul]
    exact le_add_of_nonneg_right (by positivity)
  · intro n ξ hξ
    have hmc : ContDiff ℝ ∞ fun z => m (z, ξ) := contDiffOn_univ.1
      (hm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z _ => ⟨mem_univ _, hξ⟩)
    have h1 : HolomorphicCurve.dbar (fun ξ => ∫ z in K n, (1 : ℝ) • r (z, ξ)) ξ =
        ∫ z in K n, HolomorphicCurve.dbar (fun z => m (z, ξ)) z := by
      let L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
        (I • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.apply ℝ ℂ I)
      have h2 : ∀ f : ℂ → ℂ, HolomorphicCurve.dbar f ξ = L (fderiv ℝ f ξ) := fun f => rfl
      have h3 := hr'.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      rw [h2, (ParametricSetIntegral.hasFDerivAt_setIntegral hD uniqueDiffOn_univ (hKc n)
        (subset_univ _) (continuousOn_const (c := (1 : ℝ))) h3 hξ).fderiv,
        ← L.integral_comp_comm]
      · refine setIntegral_congr_fun (hKc n).measurableSet fun z _ => ?_
        have h4 := (h3.differentiableOn one_ne_zero (ξ, z) ⟨hξ, mem_univ _⟩).hasFDerivWithinAt
        have h5 : MapsTo (fun q : ℂ => (q, z)) D (D ×ˢ univ) := fun q hq => ⟨hq, mem_univ z⟩
        have h6 := (HasFDerivWithinAt.comp ξ h4 (hasFDerivAt_prodMk_left ξ z).hasFDerivWithinAt
          h5).hasFDerivAt (hD.mem_nhds hξ)
        rw [← h z ξ hξ, h2, one_smul]
        exact congrArg L h6.fderiv.symm
      · have h4 := (h3.continuousOn_fderivWithin (hD.uniqueDiffOn.prod uniqueDiffOn_univ)
          le_rfl).comp (s := K n) (f := fun z => (ξ, z)) (by fun_prop) fun z _ => ⟨hξ, mem_univ z⟩
        simp only [one_smul]
        exact (h4.clm_comp continuousOn_const).integrableOn_compact (hKc n)
    rw [h1]
    refine (norm_setIntegral_dbar_le hmc (fun z => hp z ξ hξ) n.cast_nonneg fun z hz =>
      (hC z ξ hξ).2.trans_eq (by rw [hz])).trans ?_
    exact le_add_of_nonneg_left (mul_nonneg hC0 (hε1 n))

end FurtherProofs.PropertyP
