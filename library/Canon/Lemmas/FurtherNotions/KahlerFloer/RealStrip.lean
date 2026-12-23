/-
The strip at a point where two equal lines meet.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The strip with real edges

A bounded holomorphic function on the strip that is real on both edges is constant.  So the
Cauchy-Riemann operator on sections that are real on both edges has no kernel, but it is not onto:
it is the operator of a constant strip at a point where two Lagrangian lines are equal.

## Main results

* `FurtherNotions.KahlerFloer.eq_of_real_edges`
* `FurtherNotions.KahlerFloer.eq_zero_of_operator_lineRep`,
  `FurtherNotions.KahlerFloer.not_surjOn_operator_lineRep`
-/

open Set Complex HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- A bounded holomorphic function of the strip that is real on the edges is real. -/
theorem im_eq_zero_of_edges {f : ℂ → ℂ} {C : ℝ} (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo 0 1))
    (hb : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ‖f z‖ ≤ C)
    (h : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (f z).im = 0) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    (f z).im = 0 := by
  have key : ∀ ε : ℝ, |ε| = 1 → 0 ≤ ε * (f z).im := fun ε hε => by
    have hn : ∀ w, ‖exp (ε * I * f w)‖ = Real.exp (-(ε * (f w).im)) := fun w => by
      rw [norm_exp]
      congr 1
      simp
    have hg : Differentiable ℂ fun w => exp (ε * I * w) := by fun_prop
    have h1 := PhragmenLindelof.vertical_strip (f := fun w => exp (ε * I * f w)) (C := 1) (z := z)
      (hg.comp_diffContOnCl hf)
      ⟨0, by positivity, 0, .of_bound (Real.exp C) (Filter.eventually_inf_principal.2
        (.of_forall fun w hw => ?_))⟩ (fun w hw => ?_) (fun w hw => ?_) hz.1 hz.2
    · rw [hn, Real.exp_le_one_iff] at h1
      linarith
    · rw [hn, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
      calc -(ε * (f w).im) ≤ |ε * (f w).im| := neg_le_abs _
        _ ≤ ‖f w‖ := by rw [abs_mul, hε, one_mul]; exact abs_im_le_norm _
        _ ≤ C := hb w (Ioo_subset_Icc_self hw)
    · rw [hn, h w (.inl hw)]
      simp
    · rw [hn, h w (.inr hw)]
      simp
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  linarith

/-- **A bounded holomorphic function of the strip that is real on both edges is constant.** -/
theorem eq_of_real_edges {ζ : ℝ × ℝ → ℂ} {C : ℝ} (hc : ContinuousOn ζ HeegaardFloer.strip)
    (hd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), DifferentiableAt ℝ ζ p ∧
      fderiv ℝ ζ p (1, 0) + I * fderiv ℝ ζ p (0, 1) = 0)
    (hb : ∀ p ∈ HeegaardFloer.strip, ‖ζ p‖ ≤ C) (h : ∀ t, (ζ (0, t)).im = 0 ∧ (ζ (1, t)).im = 0)
    {p q : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (hq : q ∈ HeegaardFloer.strip) : ζ p = ζ q := by
  set f : ℂ → ℂ := fun z => ζ (z.re, z.im)
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc (0 : ℝ) 1 := by
    rw [closure_preimage_re, closure_Ioo zero_ne_one]
  have hfc : ContinuousOn f (re ⁻¹' Icc (0 : ℝ) 1) :=
    hc.comp (f := fun z : ℂ => (z.re, z.im)) (by fun_prop) fun z hz => ⟨hz, trivial⟩
  have hfd : ∀ z ∈ re ⁻¹' Ioo (0 : ℝ) 1, DifferentiableAt ℂ f z := fun z hz => by
    obtain ⟨h1, h2⟩ := hd (z.re, z.im) ⟨hz, trivial⟩
    have h3 : HasFDerivAt f ((fderiv ℝ ζ (z.re, z.im)).comp (reCLM.prod imCLM)) z :=
      h1.hasFDerivAt.comp z (reCLM.prod imCLM).hasFDerivAt
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := (1 : ℂ →L[ℂ] ℂ).smulRight
      (fderiv ℝ ζ (z.re, z.im) (1, 0))) h3 (ContinuousLinearMap.ext fun w => ?_)).differentiableAt
    have h4 : (w.re, w.im) = w.re • ((1, 0) : ℝ × ℝ) + w.im • ((0, 1) : ℝ × ℝ) := by simp
    change w * fderiv ℝ ζ (z.re, z.im) (1, 0) = fderiv ℝ ζ (z.re, z.im) (w.re, w.im)
    rw [h4, map_add, map_smul, map_smul, real_smul, real_smul]
    conv_lhs => rw [← re_add_im w]
    linear_combination (w.im * I) * h2 - w.im * fderiv ℝ ζ (z.re, z.im) (0, 1) * I_mul_I
  have hreal : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (f z).im = 0 := fun z hz =>
    im_eq_zero_of_edges (C := C) ⟨fun w hw => (hfd w hw).differentiableWithinAt, hcl ▸ hfc⟩
      (fun w hw => hb _ ⟨hw, trivial⟩) (fun w hw => by
        rcases hw with hw | hw <;> simp only [f, hw]
        exacts [(h _).1, (h _).2]) hz
  have hopen : IsOpen (re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage continuous_re
  have hderiv : (re ⁻¹' Ioo (0 : ℝ) 1).EqOn (deriv f) 0 := fun z hz => by
    have h1 := (hfd z hz).hasDerivAt
    have h2 : ∀ v : ℂ, (v * deriv f z).im = 0 := fun v => by
      have h3 : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
      have h4 : HasDerivAt (fun t : ℝ => (f (z + t * v)).im) (v * deriv f z).im 0 :=
        imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp))
      refine h4.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have h5 : ∀ᶠ t : ℝ in 𝓝 0, z + t * v ∈ re ⁻¹' Ioo (0 : ℝ) 1 :=
        h3.continuousAt.eventually_mem (hopen.mem_nhds (by simpa using hz))
      exact h5.mono fun t ht => hreal _ (Ioo_subset_Icc_self ht)
    have h6 := h2 1
    have h7 := h2 I
    simp at h6 h7
    exact Complex.ext h7 h6
  have hpre : IsPreconnected (re ⁻¹' Ioo (0 : ℝ) 1) :=
    ((convex_Ioo (0 : ℝ) 1).is_linear_preimage reLm.isLinear).isPreconnected
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ re ⁻¹' Ioo (0 : ℝ) 1 := by norm_num
  have heq : EqOn f (fun _ => f (1 / 2 : ℝ)) (re ⁻¹' Icc (0 : ℝ) 1) :=
    EqOn.of_subset_closure (fun z hz => hopen.is_const_of_deriv_eq_zero hpre
      (fun w hw => (hfd w hw).differentiableWithinAt) hderiv hz hhalf) hfc continuousOn_const
      (preimage_mono Ioo_subset_Icc_self) hcl.ge
  exact (heq (x := ⟨p.1, p.2⟩) hp.1).trans (heq (x := ⟨q.1, q.2⟩) hq.1).symm

/-! ### The constant strip at a point of one line -/

theorem isWhitneyDisk_line :
    IsWhitneyDisk realAxis realAxis (0 : Fin 1 → ℂ) 0 (ContinuousMap.const _ 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Complex.zero_im, fun _ _ _ => Complex.zero_im⟩

/-- The class of the constant disk at the origin, for the real axis taken twice. -/
def lineClass : WhitneyClass realAxis realAxis (0 : Fin 1 → ℂ) 0 :=
  Quot.mk _ ⟨_, isWhitneyDisk_line⟩

/-- The constant strip at the origin with its standard frame. -/
def lineRep : StripRep 1 (Fin 1 → ℂ) := planeRep (fun _ => 0) (fun _ => 1) fun _ => 0

theorem isSmoothlyOver_lineRep : lineRep.IsSmoothlyOver lineClass := by
  have hend : ∀ σ : ℤˣ, lineRep.HasEnd (0 : Fin 1 → ℂ) σ := fun σ => by
    simpa [lineRep] using hasEnd_planeRep (u := fun _ => 0) (F := fun _ => 1) (a := fun _ => 0)
      (σ := σ) one_pos (x := 0) isOpen_univ (subset_univ _) (Gu := fun _ => 0) (GF := fun _ => 1)
      (Ga := fun _ => 0) contDiffOn_const contDiffOn_const contDiffOn_const (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => rfl) (L := fun _ => 1)
      (fun _ _ => one_ne_zero) (fun _ => differentiableAt_const _) (fun _ _ => rfl)
      fun _ _ => by simp
  refine isSmoothlyOver_planeRep _ isWhitneyDisk_line rfl
    (fun p _ => by unfold diskExtension; split <;> simp) contDiffOn_const contDiffOn_const
    contDiff_const (fun _ _ => one_ne_zero) (fun t => ?_) (hend _) (hend _) fun σ =>
    ⟨fun _ => 1, contDiff_const, fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp⟩⟩
  have h : tangentVectors realAxis (single (0 : ℂ)) = realAxis :=
    tangentVectors_line (Complex.imCLM.comp coord) (by simp)
  have h1 : scalarMul 1 '' realVectors 1 = realAxis := by
    ext w
    simp only [mem_image, realAxis, mem_ofPred, realVectors, scalarMul_apply, one_smul]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv 0, fun h => ⟨w, fun k => Subsingleton.elim k 0 ▸ h, rfl⟩⟩
  exact ⟨h1.trans h.symm, h1.trans h.symm⟩

theorem isLinearization_lineRep : lineRep.IsLinearization standardStructure :=
  isLinearization_planeRep (fun _ _ => one_ne_zero) (fun _ _ => differentiableAt_const _)
    fun p _ => by simp

/-- Its operator is the Cauchy-Riemann operator. -/
theorem operator_lineRep {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : DifferentiableAt ℝ (fun q => ξ q 0) p ∧
      fderiv ℝ (fun q => ξ q 0) p (1, 0) + I * fderiv ℝ (fun q => ξ q 0) p (0, 1) =
        lineRep.operator standardStructure ξ p 0 := by
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hn : HeegaardFloer.strip ∈ 𝓝 p :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hξd : DifferentiableAt ℝ ξ p :=
    ((hξ.1.2.1.differentiableOn (by simp)) p hps).differentiableAt hn
  have h1 : HasFDerivAt (fun q => ξ q 0) (coord.comp (fderiv ℝ ξ p)) p :=
    coord.hasFDerivAt.comp p hξd.hasFDerivAt
  refine ⟨h1.differentiableAt, ?_⟩
  simp only [h1.fderiv, StripRep.operator, if_pos hps, fderivWithin_of_mem_nhds hn]
  simp only [lineRep, planeRep_potential, planeRep_coframe, planeRep_frame, inv_one, ofReal_zero,
    mul_zero, Pi.add_apply]
  change fderiv ℝ ξ p (1, 0) 0 + I * fderiv ℝ ξ p (0, 1) 0 =
    fderiv ℝ ξ p (1, 0) 0 + 1 * (I * (1 * fderiv ℝ ξ p (0, 1) 0)) + 0 * ξ p 0
  ring

/-- The sections decay. -/
theorem exists_norm_section_le {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ p ∈ HeegaardFloer.strip, ‖ξ p 0‖ ≤ C * Real.exp (-δ * |p.2|) ∧
      ‖ξ p 0‖ ≤ C := by
  obtain ⟨δ, hδ, C, hC⟩ := hξ.1.2.2 0
  have hC' : ∀ p ∈ HeegaardFloer.strip, ‖ξ p 0‖ ≤ C * Real.exp (-δ * |p.2|) := fun p hp =>
    (norm_le_pi_norm (ξ p) 0).trans (by simpa using hC p hp)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC' (0, 0) ⟨left_mem_Icc.2 zero_le_one, trivial⟩)
    simpa using this
  refine ⟨δ, hδ, C, hC0, fun p hp => ⟨hC' p hp, (hC' p hp).trans (mul_le_of_le_one_right hC0
    (Real.exp_le_one_iff.2 ?_))⟩⟩
  have := mul_nonneg hδ.le (abs_nonneg p.2)
  linarith

theorem tendsto_exp_neg_mul_abs {δ C : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) Filter.atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C

/-- **It has no kernel.** -/
theorem eq_zero_of_operator_lineRep {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1)
    (h : lineRep.operator standardStructure ξ = 0) : ξ = 0 := by
  obtain ⟨δ, hδ, C, -, hC⟩ := exists_norm_section_le hξ
  have h0 : ∀ t : ℝ, (0, t) ∈ HeegaardFloer.strip := fun t => ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  funext p k
  rw [Subsingleton.elim k 0]
  by_cases hp : p ∈ HeegaardFloer.strip
  swap
  · rw [hξ.1.1 p hp]
    rfl
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_exp_neg_mul_abs (C := C) hδ) fun t => ?_)
  rw [show ξ p 0 = ξ (0, t) 0 from eq_of_real_edges (ζ := fun q => ξ q 0)
    ((continuous_apply 0).comp_continuousOn hξ.1.2.1.continuousOn)
    (fun q hq => ⟨(operator_lineRep hξ hq).1, by rw [(operator_lineRep hξ hq).2, h]; rfl⟩)
    (fun q hq => (hC q hq).2) (fun t => ⟨(hξ.2 t).1 0, (hξ.2 t).2 0⟩) hp (h0 t)]
  exact (hC _ (h0 t)).1

/-- The derivative of a smooth step vanishes far from the origin. -/
theorem eventually_deriv_smoothTransition {t : ℝ} (ht : 2 ≤ |t|) :
    ∀ᶠ r in 𝓝 t, deriv Real.smoothTransition r = 0 := by
  rcases le_abs.1 ht with h | h
  · filter_upwards [lt_mem_nhds (show 1 < t by linarith)] with r hr
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ((lt_mem_nhds hr).mono fun x hx =>
      Real.smoothTransition.one_of_one_le hx.le), deriv_const]
  · filter_upwards [gt_mem_nhds (show t < 0 by linarith)] with r hr
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 0) ((gt_mem_nhds hr).mono fun x hx =>
      Real.smoothTransition.zero_of_nonpos hx.le), deriv_const]

/-- The section `i ρ' t` for a smooth step `ρ`. -/
def stepVelocity : ℝ × ℝ → Fin 1 → ℂ := toSection fun p => I * deriv Real.smoothTransition p.2

theorem stepVelocity_mem : stepVelocity ∈ stripTargets 1 := by
  have hs : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.iterate_deriv 1
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => single (I * deriv Real.smoothTransition p.2) :=
    single.contDiff.comp (contDiff_const.mul (ofRealCLM.contDiff.comp (hs.comp contDiff_snd)))
  refine mem_stripTargets_of_ends (fun p hp => by simp [stepVelocity, toSection, hp])
    (hF.contDiffOn.congr fun p hp => by simp [stepVelocity, toSection, hp]) fun σ n =>
    ⟨1, one_pos, 0, 2, fun p hp hp2 => ?_⟩
  have h1 : 2 ≤ |p.2| := hp2.trans (by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using le_abs_self p.2
    · simpa using neg_le_abs p.2)
  have h2 : (fun q => stepVelocity q - 0) =ᶠ[𝓝[HeegaardFloer.strip] p] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.eventually (eventually_deriv_smoothTransition h1))] with q hq hq2
    simp [stepVelocity, toSection, hq, hq2]
  rw [h2.iteratedFDerivWithin_eq (h2.eq_of_nhdsWithin hp), iteratedFDerivWithin_fun_zero]
  simp

/-- **It is not onto.** -/
theorem not_surjOn_operator_lineRep :
    ¬ SurjOn (lineRep.operator standardStructure) (stripSections 1) (stripTargets 1) := by
  intro h
  obtain ⟨ξ, hξ, hξf⟩ := h stepVelocity_mem
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_norm_section_le hξ
  have h0 : ∀ t : ℝ, (0, t) ∈ HeegaardFloer.strip := fun t => ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have hρ : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (Real.smoothTransition q.2 : ℂ))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((deriv Real.smoothTransition p.2 : ℝ) : ℂ)) p :=
    fun p => by
      have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        p.2).hasDerivAt.ofReal_comp
      exact (h1.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by ext <;> simp)
  have h1 : ∀ t : ℝ, ξ (0, t) 0 - Real.smoothTransition t =
      ξ (0, -t) 0 - Real.smoothTransition (-t) := fun t =>
    eq_of_real_edges (ζ := fun q => ξ q 0 - Real.smoothTransition q.2) (C := C + 1)
      (((continuous_apply 0).comp_continuousOn hξ.1.2.1.continuousOn).sub
        (continuous_ofReal.comp
          (Real.smoothTransition.continuous.comp continuous_snd)).continuousOn)
      (fun q hq => by
        obtain ⟨h2, h3⟩ := operator_lineRep hξ hq
        refine ⟨h2.sub (hρ q).differentiableAt, ?_⟩
        rw [(h2.hasFDerivAt.fun_sub (hρ q)).fderiv]
        rw [hξf] at h3
        have h4 : stepVelocity q 0 = I * deriv Real.smoothTransition q.2 :=
          toSection_apply ⟨Ioo_subset_Icc_self hq.1, trivial⟩ 0
        simp
        linear_combination h3 + h4)
      (fun q hq => (norm_sub_le _ _).trans (add_le_add (hC q hq).2 (by
        rw [norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)))
      (fun t => ⟨by simpa using (hξ.2 t).1 0, by simpa using (hξ.2 t).2 0⟩) (h0 t) (h0 (-t))
  have h2 : ∀ᶠ t : ℝ in Filter.atTop, (1 : ℝ) ≤ 2 * C * Real.exp (-δ * |t|) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have h3 := h1 t
    rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.zero_of_nonpos (by linarith),
      ofReal_one, ofReal_zero, sub_zero, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h3
    have h4 := (hC _ (h0 t)).1
    have h5 := (hC _ (h0 (-t))).1
    rw [abs_neg] at h5
    calc (1 : ℝ) = ‖ξ (0, t) 0 - ξ (0, -t) 0‖ := by rw [h3, norm_one]
      _ ≤ ‖ξ (0, t) 0‖ + ‖ξ (0, -t) 0‖ := norm_sub_le _ _
      _ ≤ 2 * C * Real.exp (-δ * |t|) := by linarith
  exact absurd (ge_of_tendsto (tendsto_exp_neg_mul_abs (C := 2 * C) hδ) h2) (by norm_num)

end FurtherNotions.KahlerFloer
