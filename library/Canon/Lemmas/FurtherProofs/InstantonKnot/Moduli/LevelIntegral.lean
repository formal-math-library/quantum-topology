/-
The integral of a closed form over two levels of a function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.AtlasDensity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Convergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MetricStokes

/-!
# Closed forms on the levels of a function

A metric space has parametrisations by open parts of a vector space, with closed forms of one degree
less than the dimension.  A function on the space is differentiable in the parametrisations, and
near two of its values the space is the product of an interval and of a measure space.  Then the
integral of the form is the same over both levels.  The function need not be regular between them.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOrientedAtlas V φ b`: parametrisations `φ i` of open sets, with
  forms `b i`.
* `FurtherProofs.InstantonKnot.IsProductEnd`: the space is a product over an interval of levels.

## Main result

* `FurtherProofs.InstantonKnot.IsOrientedAtlas.integral_eq`: the integrals over two levels.
-/

open Set Filter Topology MeasureTheory Module
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The exterior derivative of a product with a function. -/
theorem extDeriv_smul_apply {f : E → ℝ} {b : E → E [⋀^Fin k]→L[ℝ] ℝ} {s : E}
    (hf : DifferentiableAt ℝ f s) (hb : DifferentiableAt ℝ b s) (v : Fin (k + 1) → E) :
    extDeriv (fun u => f u • b u) s v =
      f s * extDeriv b s v + mulForm (fderiv ℝ f s) (b s) v := by
  have h0 : extDeriv (fun u => f u • b u) s v = _ := extDeriv_apply (hf.smul hb) v
  rw [h0, extDeriv_apply hb, mulForm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : HasFDerivAt (fun u => b u (i.removeNth v)) _ s :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).hasFDerivAt.comp s hb.hasFDerivAt
  have h1 : HasFDerivAt (fun u => (f • b) u (i.removeNth v)) _ s := hf.hasFDerivAt.mul h2
  have h3 : (b s).toMultilinearMap (i.removeNth v) = b s (i.removeNth v) := rfl
  rw [h1.fderiv, h2.fderiv, h3]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The product of the coordinate on the line with a form. -/
theorem mulForm_fst_parameterBasis (b : (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) (e : Basis (Fin k) ℝ E) :
    mulForm (.fst ℝ ℝ E) b (parameterBasis e) = b fun m => (0, e m) := by
  rw [mulForm_apply, coe_parameterBasis, Fin.sum_univ_succ]
  simp [Fin.removeNth_zero]

/-- Parametrisations of a metric space by open parts of a vector space, with forms that correspond
to each other where the parametrisations meet. -/
structure IsOrientedAtlas {S ι : Type*} [PseudoEMetricSpace S] (V : ι → Set E) (φ : ι → E → S)
    (b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) : Prop where
  isOpen (i : ι) : IsOpen (V i)
  isOpenEmbedding (i : ι) : IsOpenEmbedding ((V i).domRestrict (φ i))
  locallyLipschitzOn (i : ι) : LocallyLipschitzOn (V i) (φ i)
  contDiffOn (i : ι) : ContDiffOn ℝ 1 (b i) (V i)
  change (i j : ι) {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (h : φ i s = φ j t) :
    ∃ (θ : E → E) (θ' : E →L[ℝ] E), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, φ j (θ u) = φ i u) ∧ 0 < θ'.det ∧
        b i s = (b j t).compContinuousLinearMap θ'

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S ι : Type*}
  [PseudoEMetricSpace S] [MeasurableSpace S] [BorelSpace S] [Countable ι] {V : ι → Set E}
  {φ : ι → E → S} {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ}

/-- **Stokes' theorem** for the products of closed forms with functions of `p`, for a measure for
which the parametrisations have densities. -/
theorem exists_setIntegral_eq_zero (h : IsOrientedAtlas V φ b) (ν : Measure E) [ν.IsAddHaarMeasure]
    (e : Basis (Fin (k + 1)) ℝ E) {p : S → ℝ} (hp : ∀ i, ContDiffOn ℝ 1 (p ∘ φ i) (V i))
    (hb : ∀ i, ∀ s ∈ V i, extDeriv (b i) s = 0) {C : Set S} (hC : IsCompact C)
    (hC' : IsClosed C) (hcov : ∀ x ∈ C, ∃ i, ∃ s ∈ V i, φ i s = x) :
    ∃ (μ : Measure S) (g : ι → E → ℝ) (w : S → ℝ), (∀ i, IsDensityChart μ ν (V i) (φ i) (g i)) ∧
      (∀ i, ∀ s ∈ V i, 0 < g i s ∧
        g i s * w (φ i s) = mulForm (fderiv ℝ (p ∘ φ i) s) (b i s) e) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ →
        (∀ i, ∀ s ∈ V i, φ i s ∉ C → χ (p (φ i s)) • b i s = 0) →
          IntegrableOn (fun x => deriv χ (p x) * w x) C μ ∧
            ∫ x in C, deriv χ (p x) * w x ∂μ = 0 := by
  obtain ⟨μ, g, hμ, hg, hgg⟩ := exists_isDensityChart (V := V) (φ := φ) ν h.isOpen
    h.isOpenEmbedding fun i j s t hs ht hst => by
      obtain ⟨θ, θ', h1, h2, h3, h4, -⟩ := h.change i j hs ht hst
      exact ⟨θ, θ', h1, h2, h3, h4.ne'⟩
  have hA (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) :
      IsFormAtlas V φ g fun i s => χ (p (φ i s)) • b i s :=
    { isOpen := h.isOpen
      isOpenEmbedding := h.isOpenEmbedding
      locallyLipschitzOn := h.locallyLipschitzOn
      pos := fun i _ hs => hg i _ hs
      contDiffOn := fun i => (hχ.comp_contDiffOn (hp i)).smul (h.contDiffOn i)
      change := fun i j s t hs ht hst => by
        obtain ⟨θ, θ', h1, h2, h3, h4, h5⟩ := h.change i j hs ht hst
        refine ⟨θ, θ', h1, h2, h3, h4, ?_, ?_⟩
        · rw [hgg i j s θ θ' hs (h1 ▸ ht) h2 h3, abs_of_pos h4, h1]
        · rw [h5, hst]
          rfl }
  obtain ⟨w, -, hw⟩ := (hA (fun _ => 1) contDiff_const).exists_mulForm e p
  simp only [one_smul] at hw
  refine ⟨μ, g, w, hμ, fun i s hs => ⟨hg i s hs, hw i s hs⟩, fun χ hχ h0 => ?_⟩
  have hd (i : ι) {s : E} (hs : s ∈ V i) : extDeriv (fun s => χ (p (φ i s)) • b i s) s e =
      g i s * (deriv χ (p (φ i s)) * w (φ i s)) := by
    have h1 : DifferentiableAt ℝ (p ∘ φ i) s :=
      ((hp i).contDiffAt ((h.isOpen i).mem_nhds hs)).differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun s => χ (p (φ i s))) _ s := HasDerivAt.comp_hasFDerivAt s
      ((hχ.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := p (φ i s))) h1.hasFDerivAt
    rw [extDeriv_smul_apply h2.differentiableAt (((h.contDiffOn i).contDiffAt
      ((h.isOpen i).mem_nhds hs)).differentiableAt one_ne_zero), hb i s hs, h2.fderiv,
      mul_left_comm, hw i s hs]
    simp [mulForm_apply, Finset.mul_sum, mul_left_comm, mul_assoc]
  have h1 := (hA χ hχ).integral_eq_zero e hμ hC hcov (fun i s hs hsC => h0 i s hs hsC)
    (f := C.indicator fun x => deriv χ (p x) * w x) (fun x hx => indicator_of_notMem hx _)
    fun i s hs => by
      rw [hd i hs]
      by_cases hsC : φ i s ∈ C
      · rw [indicator_of_mem hsC]
      · rw [indicator_of_notMem hsC, mul_zero, ← hd i hs, extDeriv_eq_zero_of_eventuallyEq]
        · rfl
        · have h3 : ContinuousAt (φ i) s := (continuousOn_iff_continuous_domRestrict.2
            (h.isOpenEmbedding i).continuous).continuousAt ((h.isOpen i).mem_nhds hs)
          filter_upwards [h3.eventually (hC'.isOpen_compl.mem_nhds hsC),
            (h.isOpen i).mem_nhds hs] with u h4 h5
          exact h0 i u h5 h4
  rwa [integrable_indicator_iff hC'.measurableSet, integral_indicator hC'.measurableSet] at h1

end IsOrientedAtlas

/-- Over the levels in `I` of the function `p`, the space is the product of `I` with the measure
space `X`, and the forms are those of the function `f` on `X`. -/
structure IsProductEnd {S ι X : Type*} [MeasurableSpace E] [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (ν : Measure E) (e : Basis (Fin k) ℝ E) (p : S → ℝ) (I : Set ℝ)
    (V : ι → Set (ℝ × E)) (φ : ι → ℝ × E → S) (b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) :
    Prop where
  exists_map : ∃ j : ℝ → X → S, (∀ x, p x ∈ I → ∃ y, j (p x) y = x) ∧
    (∀ t ∈ I, (j t).Injective ∧ ∀ y, p (j t y) = t) ∧ ∃ (n : ℕ) (U : Fin n → Set E)
      (ψ : Fin n → E → X) (g : Fin n → E → ℝ) (i : Fin n → ι), (∀ y, ∃ c, ∃ u ∈ U c, ψ c u = y) ∧
        ∀ c, IsOpen (U c) ∧ IsDensityChart μ ν (U c) (ψ c) (g c) ∧ ∀ t ∈ I, ∀ u ∈ U c,
          (t, u) ∈ V (i c) ∧ φ (i c) (t, u) = j t (ψ c u) ∧
            b (i c) (t, u) (fun m => (0, e m)) = g c u * f (ψ c u)

section Product

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [SFinite ν] {S ι X : Type*}
  [MeasurableSpace S] [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {e : Basis (Fin k) ℝ E}
  {p : S → ℝ} {I : Set ℝ} {V : ι → Set (ℝ × E)} {φ : ι → ℝ × E → S}
  {b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ}

omit [BorelSpace E] [SFinite ν] [MeasurableSpace S] in
/-- The parametrisations of the product cover it. -/
theorem IsProductEnd.exists_apply_eq (h : IsProductEnd μ f ν e p I V φ b) {x : S} (hx : p x ∈ I) :
    ∃ i, ∃ s ∈ V i, φ i s = x := by
  obtain ⟨j, hj, -, n, U, ψ, g, i, hcov, hc⟩ := h.exists_map
  obtain ⟨y, hy⟩ := hj x hx
  obtain ⟨c, u, hu, rfl⟩ := hcov y
  obtain ⟨h1, h2, -⟩ := (hc c).2.2 _ hx u hu
  exact ⟨i c, _, h1, h2.trans hy⟩

/-- **Integrals over a product.** -/
theorem IsProductEnd.setIntegral_eq (h : IsProductEnd μ f ν e p I V φ b) (hI : IsOpen I)
    {μ' : Measure S} {g : ι → ℝ × E → ℝ}
    (hg : ∀ i, IsDensityChart μ' (volume.prod ν) (V i) (φ i) (g i)) {w : S → ℝ}
    (hw : ∀ i, ∀ s ∈ V i,
      g i s * w (φ i s) = mulForm (fderiv ℝ (p ∘ φ i) s) (b i s) (parameterBasis e))
    {q : ℝ → ℝ} (hq : ∫ t in I, q t ≠ 0)
    (hint : IntegrableOn (fun x => q (p x) * w x) (p ⁻¹' I) μ') :
    ∫ x in p ⁻¹' I, q (p x) * w x ∂μ' = (∫ t in I, q t) * ∫ y, f y ∂μ := by
  obtain ⟨j, hj, hjI, n, U, ψ, g', i, hcov, hc⟩ := h.exists_map
  -- the parts of `X`
  let A : Fin n → Set X := disjointed fun c => ψ c '' U c
  have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
  have hUm (c : Fin n) : MeasurableSet (ψ c '' U c) :=
    (hc c).2.1.measurableSet_image (hc c).1.measurableSet Subset.rfl
  have hAm (c : Fin n) : MeasurableSet (A c) := by
    rw [show A c = _ from disjointed_eq_inter_compl _ c]
    exact (hUm c).inter (.iInter fun d => .iInter fun _ => (hUm d).compl)
  have hAU : ⋃ c, A c = univ := by
    rw [iUnion_disjointed]
    exact eq_univ_of_forall fun y => mem_iUnion.2 (hcov y)
  -- and of the parameters
  let B (c : Fin n) : Set E := U c ∩ ψ c ⁻¹' A c
  have hBm (c : Fin n) : MeasurableSet (B c) := (hc c).2.1.measurableSet_inter_preimage (hAm c)
  have hBA (c : Fin n) : ψ c '' B c = A c := by
    rw [image_inter_preimage, inter_eq_right]
    exact disjointed_subset _ c
  have hV (c : Fin n) : I ×ˢ B c ⊆ V (i c) := fun z hz => ((hc c).2.2 z.1 hz.1 z.2 hz.2.1).1
  have hpφ (c : Fin n) {z : ℝ × E} (hz : z ∈ I ×ˢ U c) : p (φ (i c) z) = z.1 := by
    rw [← Prod.mk.eta (p := z), ((hc c).2.2 z.1 hz.1 z.2 hz.2).2.1, (hjI _ hz.1).2]
  have hprod (c : Fin n) : IntegrableOn f (A c) μ ∧
      ∫ x in φ (i c) '' (I ×ˢ B c), q (p x) * w x ∂μ' = (∫ t in I, q t) * ∫ y in A c, f y ∂μ := by
    have h1 : ∀ z ∈ I ×ˢ B c, g (i c) z * (q (p (φ (i c) z)) * w (φ (i c) z)) =
        q z.1 * (g' c z.2 * f (ψ c z.2)) := fun z hz => by
      have h2 : p ∘ φ (i c) =ᶠ[𝓝 z] Prod.fst := by
        filter_upwards [(hI.prod (hc c).1).mem_nhds ⟨hz.1, hz.2.1⟩] with u hu using hpφ c hu
      rw [mul_left_comm, hw (i c) z (hV c hz), h2.fderiv_eq, fderiv_fst,
        mulForm_fst_parameterBasis, hpφ c ⟨hz.1, hz.2.1⟩,
        ← ((hc c).2.2 z.1 hz.1 z.2 hz.2.1).2.2]
    have h2 := (hI.measurableSet.prod (hBm c))
    constructor
    · have h3 := ((hg (i c)).integrableOn_image_iff h2 (hV c) fun x => q (p x) * w x).1
        (hint.mono_set (image_subset_iff.2 fun z hz => by
          rw [mem_preimage, mem_preimage, hpφ c ⟨hz.1, hz.2.1⟩]
          exact hz.1))
      rw [integrableOn_congr_fun h1 h2, IntegrableOn, ← Measure.prod_restrict] at h3
      have h4 : ∃ᵐ t ∂volume.restrict I, q t ≠ 0 := fun h4 => hq (by
        rw [integral_congr_ae (g := fun _ => 0) (h4.mono fun t ht => not_not.1 ht), integral_zero])
      obtain ⟨t, ht, h5⟩ := (h4.and_eventually h3.prod_right_ae).exists
      rw [← hBA c, (hc c).2.1.integrableOn_image_iff (hBm c) inter_subset_left]
      exact (integrable_const_mul_iff ht.isUnit _).1 h5
    · rw [(hg (i c)).setIntegral_image h2 (hV c), setIntegral_congr_fun h2 h1,
        setIntegral_prod_mul q fun u => g' c u * f (ψ c u), ← hBA c,
        (hc c).2.1.setIntegral_image (hBm c) inter_subset_left]
  have hun : p ⁻¹' I = ⋃ c, φ (i c) '' (I ×ˢ B c) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun c => ?_)
    swap
    · refine image_subset_iff.2 fun z hz => ?_
      rw [mem_preimage, mem_preimage, hpφ c ⟨hz.1, hz.2.1⟩]
      exact hz.1
    obtain ⟨y, hy⟩ := hj x hx
    obtain ⟨c, hyc⟩ := mem_iUnion.1 (hAU ▸ mem_univ y)
    obtain ⟨u, hu, huy⟩ := (hBA c).symm ▸ hyc
    exact mem_iUnion.2 ⟨c, (p x, u), ⟨hx, hu⟩, by
      rw [((hc c).2.2 _ hx u hu.1).2.1, huy, hy]⟩
  have hdis : Pairwise (Function.onFun Disjoint fun c => φ (i c) '' (I ×ˢ B c)) := fun c d hcd => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h1⟩
    have h2 := congrArg p h1
    rw [hpφ d ⟨hz'.1, hz'.2.1⟩, hpφ c ⟨hz.1, hz.2.1⟩] at h2
    rw [← Prod.mk.eta (p := z), ← Prod.mk.eta (p := z'), ((hc c).2.2 _ hz.1 _ hz.2.1).2.1,
      ((hc d).2.2 _ hz'.1 _ hz'.2.1).2.1, h2] at h1
    exact disjoint_left.1 (hAd hcd) hz.2.2 ((hjI _ hz.1).1 h1 ▸ hz'.2.2)
  rw [hun] at hint ⊢
  rw [integral_iUnion_fintype (fun c => (hg (i c)).measurableSet_image
    (hI.measurableSet.prod (hBm c)) (hV c)) hdis fun c =>
      hint.mono_set (subset_iUnion (fun c => φ (i c) '' (I ×ˢ B c)) c),
    Finset.sum_congr rfl fun c _ => (hprod c).2, ← Finset.mul_sum,
    ← integral_iUnion_fintype hAm hAd fun c => (hprod c).1, hAU, setIntegral_univ]

end Product

/-- A function which rises before `1 / 4` and falls after `3 / 4`. -/
private theorem exists_bump : ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ t ∉ Ioo (0 : ℝ) 1, χ t = 0) ∧
    (∀ t, deriv χ t ≠ 0 → t ∈ Ioo (0 : ℝ) (1 / 4) ∪ Ioo (3 / 4) 1) ∧
      ∫ t in Ioo (0 : ℝ) (1 / 4), deriv χ t = 1 ∧ ∫ t in Ioo (3 / 4 : ℝ) 1, deriv χ t = -1 := by
  let χ (t : ℝ) : ℝ := Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))
  have hχ : ContDiff ℝ 1 χ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h0 (t : ℝ) : 0 ≤ χ t := mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)
  have h1 (t : ℝ) : χ t ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have h2 {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : χ t = 0 := by
    obtain h | h := lt_or_ge 0 t
    · have h3 : 1 ≤ t := not_lt.1 fun h3 => ht ⟨h, h3⟩
      simp only [χ, Real.smoothTransition.zero_of_nonpos (x := 4 * (1 - t)) (by linarith), mul_zero]
    · simp only [χ, Real.smoothTransition.zero_of_nonpos (x := 4 * t) (by linarith), zero_mul]
  have h3 {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : χ t = 1 := by
    simp only [χ, Real.smoothTransition.one_of_one_le (x := 4 * t) (by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (x := 4 * (1 - t)) (by linarith [ht.2]), mul_one]
  have h4 {a b : ℝ} (hab : a ≤ b) : ∫ t in Ioo a b, deriv χ t = χ b - χ a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub fun t _ => hχ.differentiable one_ne_zero t]
    exact (hχ.continuous_deriv le_rfl).intervalIntegrable _ _
  refine ⟨χ, hχ, fun t => h2, fun t ht => ?_, ?_, ?_⟩
  · have h5 : t ∈ Ioo (0 : ℝ) 1 := by_contra fun h =>
      ht (IsLocalMin.deriv_eq_zero (.of_forall fun u => (h2 h).trans_le (h0 u)))
    have h6 : t ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun h =>
      ht (IsLocalMax.deriv_eq_zero (.of_forall fun u => (h1 u).trans_eq (h3 h).symm))
    obtain h | h := lt_or_ge t (1 / 4)
    · exact .inl ⟨h5.1, h⟩
    · exact .inr ⟨not_le.1 fun h7 => h6 ⟨h, h7⟩, h5.2⟩
  · rw [h4 (by norm_num), h3 (t := 1 / 4) (by norm_num), h2 (t := 0) (by simp), sub_zero]
  · rw [h4 (by norm_num), h2 (t := 1) (by simp), h3 (t := 3 / 4) (by norm_num), zero_sub]

/-- **The integral of a closed form over two levels** of a function is the same, if the space is a
product near both levels. -/
theorem IsOrientedAtlas.integral_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {S ι X Y : Type*} [PseudoEMetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [Countable ι] [MeasurableSpace X] [MeasurableSpace Y]
    {V : ι → Set (ℝ × E)} {φ : ι → ℝ × E → S} {b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ}
    (h : IsOrientedAtlas V φ b) (e : Basis (Fin k) ℝ E) {p : S → ℝ} (hp : Measurable p)
    (hpφ : ∀ i, ContDiffOn ℝ 1 (p ∘ φ i) (V i)) (hb : ∀ i, ∀ s ∈ V i, extDeriv (b i) s = 0)
    {C : Set S} (hC : IsCompact C) (hC' : IsClosed C) (hcov : ∀ x ∈ C, ∃ i, ∃ s ∈ V i, φ i s = x)
    (h0 : ∀ i, ∀ s ∈ V i, p (φ i s) ∈ Ioo (0 : ℝ) 1 → φ i s ∉ C → b i s = 0) {μ : Measure X}
    {μ' : Measure Y} {f : X → ℝ} {f' : Y → ℝ} (hf : IsProductEnd μ f ν e p (Ioo 0 (1 / 4)) V φ b)
    (hf' : IsProductEnd μ' f' ν e p (Ioo (3 / 4) 1) V φ b) : ∫ x, f x ∂μ = ∫ y, f' y ∂μ' := by
  obtain ⟨χ, hχ, hχ0, hχ', hχ1, hχ2⟩ := exists_bump
  obtain ⟨μS, g, w, hg, hw, hS⟩ := h.exists_setIntegral_eq_zero (volume.prod ν) (parameterBasis e)
    hpφ hb hC hC' hcov
  obtain ⟨hint, hS⟩ := hS χ hχ fun i s hs hsC => by
    by_cases h1 : p (φ i s) ∈ Ioo (0 : ℝ) 1
    · rw [h0 i s hs h1 hsC, smul_zero]
    · rw [hχ0 _ h1, zero_smul]
  have hz : ∀ x ∉ C, deriv χ (p x) * w x = 0 := fun x hx => by
    by_contra h1
    have h2 := hχ' _ (left_ne_zero_of_mul h1)
    have h3 : p x ∈ Ioo (0 : ℝ) 1 := h2.elim (fun h => ⟨h.1, h.2.trans (by norm_num)⟩)
      fun h => ⟨(by norm_num : (0 : ℝ) < 3 / 4).trans h.1, h.2⟩
    obtain ⟨i, s, hs, rfl⟩ := h2.elim hf.exists_apply_eq hf'.exists_apply_eq
    have h4 := (hw i s hs).2
    rw [h0 i s hs h3 hx, mulForm_apply] at h4
    simp [(hw i s hs).1.ne', right_ne_zero_of_mul h1] at h4
  have hint' : Integrable (fun x => deriv χ (p x) * w x) μS :=
    (integrableOn_iff_integrable_of_support_subset fun x hx => by_contra fun h1 => hx (hz x h1)).1
      hint
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := p ⁻¹' Ioo 0 (1 / 4) ∪ p ⁻¹' Ioo (3 / 4) 1) fun x hx =>
        by_contra fun h1 => hx (hχ' _ (left_ne_zero_of_mul h1)),
    setIntegral_union (disjoint_left.2 fun x hx hx' => by
      have h1 := hx.2
      have h2 := hx'.1
      linarith) (hp measurableSet_Ioo) hint'.integrableOn hint'.integrableOn,
    hf.setIntegral_eq isOpen_Ioo hg (fun i s hs => (hw i s hs).2) (by rw [hχ1]; exact one_ne_zero)
      hint'.integrableOn,
    hf'.setIntegral_eq isOpen_Ioo hg (fun i s hs => (hw i s hs).2) (by rw [hχ2]; norm_num)
      hint'.integrableOn, hχ1, hχ2] at hS
  linarith

end FurtherProofs.InstantonKnot
