/-
Conjugate functions on the half plane that vanish alternately on the edges.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities

/-!
# Conjugate functions with mixed edges

Let `f` and `g` be conjugate for a positive weight `ρ`, so that `div (ρ ∇f) = 0`.  If on each edge
of the half plane one of them is zero and `f` tends to zero at the ends, then `f` is zero, by the
maximum principle, and `g` is constant.

## Main definitions

* `KnotContact.IsConjugate x ρ f g`: the functions are conjugate.

## Main results

* `KnotContact.IsConjugate.eq_zero`: conjugate functions with mixed edges.
* `KnotContact.IsConjugate.exists_eq`: the conjugate of zero is constant.
-/

open Bornology Filter Set Topology
open scoped ContDiff Laplacian

noncomputable section

namespace KnotContact

open Compactness (stripEnd tendsto_log_infinity tendsto_log_sub)

variable {k : ℕ} {x : Fin k → ℝ} {ρ f g : ℂ → ℝ}

/-- The functions `f` and `g` are conjugate on the half plane without the points `x i`, for the
weight `ρ`. -/
structure IsConjugate (x : Fin k → ℝ) (ρ f g : ℂ → ℝ) : Prop where
  /-- The weight is smooth. -/
  contDiffOn_weight : ContDiffOn ℝ ∞ ρ (puncturedHalf x)
  /-- The weight is positive. -/
  weight_pos : ∀ z ∈ puncturedHalf x, 0 < ρ z
  /-- The first function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ f (puncturedHalf x)
  /-- So is the second one. -/
  contDiffOn_conjugate : ContDiffOn ℝ ∞ g (puncturedHalf x)
  /-- The equation along the real axis. -/
  fderiv_one : ∀ z : ℂ, 0 < z.im → fderiv ℝ g z 1 = ρ z * fderiv ℝ f z Complex.I
  /-- The equation across it. -/
  fderiv_I : ∀ z : ℂ, 0 < z.im → fderiv ℝ g z Complex.I = -(ρ z * fderiv ℝ f z 1)

private theorem hasFDerivAt_fderiv_apply {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (a : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ f w a) ((fderiv ℝ (fderiv ℝ f) z).flip a) z := by
  simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    |>.clm_apply (hasFDerivAt_const a z)

namespace IsConjugate

variable (h : IsConjugate x ρ f g)

include h

theorem neg : IsConjugate x ρ (-f) (-g) where
  contDiffOn_weight := h.contDiffOn_weight
  weight_pos := h.weight_pos
  contDiffOn := h.contDiffOn.neg
  contDiffOn_conjugate := h.contDiffOn_conjugate.neg
  fderiv_one z hz := by
    rw [fderiv_neg, fderiv_neg]
    simp [h.fderiv_one z hz]
  fderiv_I z hz := by
    rw [fderiv_neg, fderiv_neg]
    simp [h.fderiv_I z hz]

/-- The equations hold on the edges too. -/
private theorem fderivWithin_one {z : ℂ} (hz : z ∈ puncturedHalf x) :
    fderivWithin ℝ g upperHalf z 1 = ρ z * fderivWithin ℝ f upperHalf z Complex.I := by
  have hc {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (puncturedHalf x)) (v : ℂ) :
      ContinuousOn (fun z => fderivWithin ℝ φ upperHalf z v) (puncturedHalf x) :=
    (contDiffOn_fderivWithin hφ).continuousOn.clm_apply continuousOn_const
  refine EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) (t := puncturedHalf x) (fun z hz => ?_)
    (hc h.contDiffOn_conjugate 1) (h.contDiffOn_weight.continuousOn.mul (hc h.contDiffOn Complex.I))
      (fun z => LinkDisc.mem_puncturedHalf_of_pos x) (fun z hz => ?_) hz
  · simp only [Pi.mul_apply, Compactness.fderivWithin_upperHalf hz, h.fderiv_one z hz]
  · rw [Complex.closure_setOfPred_lt_im]
    exact hz.1

/-- The equation of second order. -/
private theorem mul_laplacian {z : ℂ} (hz : 0 < z.im) :
    ρ z * (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) =
      -(fderiv ℝ ρ z 1 * fderiv ℝ f z 1 + fderiv ℝ ρ z Complex.I * fderiv ℝ f z Complex.I) := by
  have hn : {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hx : puncturedHalf x ∈ 𝓝 z :=
    mem_of_superset hn fun w => LinkDisc.mem_puncturedHalf_of_pos x
  have hle : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hf := (h.contDiffOn.contDiffAt hx).of_le hle
  have hg := (h.contDiffOn_conjugate.contDiffAt hx).of_le hle
  have hρ := ((h.contDiffOn_weight.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : (fun w => fderiv ℝ g w 1) =ᶠ[𝓝 z] fun w => ρ w * fderiv ℝ f w Complex.I :=
    eventually_of_mem hn h.fderiv_one
  have h2 : (fun w => fderiv ℝ g w Complex.I) =ᶠ[𝓝 z] fun w => -(ρ w * fderiv ℝ f w 1) :=
    eventually_of_mem hn h.fderiv_I
  have h3 := DFunLike.congr_fun ((hasFDerivAt_fderiv_apply hg 1).unique
    ((hρ.mul (hasFDerivAt_fderiv_apply hf Complex.I)).congr_of_eventuallyEq h1)) Complex.I
  have h4 := DFunLike.congr_fun ((hasFDerivAt_fderiv_apply hg Complex.I).unique
    ((hρ.mul (hasFDerivAt_fderiv_apply hf 1)).neg.congr_of_eventuallyEq h2)) 1
  have h5 := (hg.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  simp at h3 h4
  rw [h3, h4] at h5
  linarith

/-- **The maximum principle.** -/
private theorem nonpos (hedge : ∀ t : ℝ, (∀ i, t ≠ x i) → f t = 0 ∨ ∀ᶠ s : ℝ in 𝓝 t, g s = 0)
    (htop : Tendsto f (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    (hend : ∀ i, Tendsto f (𝓝[upperHalf \ {(x i : ℂ)}] (x i)) (𝓝 0)) {z₁ : ℂ}
    (hz₁ : z₁ ∈ puncturedHalf x) : f z₁ ≤ 0 := by
  by_contra! hM
  set M := f z₁
  let C : Set ℂ := {z | z ∈ puncturedHalf x ∧ M / 2 ≤ f z}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset fun z hz => ?_)
      (isBounded_def.2 ((eventually_inf_principal.1 (htop.eventually_lt_const
        (half_pos hM))).mono fun z h1 h2 => h2.2.not_gt (h1 h2.1.1)))
    have hz0 : z ∈ upperHalf := closure_minimal (fun w hw => hw.1.1)
      (isClosed_le continuous_const Complex.continuous_im) hz
    have := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hzx : ∀ i, z ≠ x i := by
      rintro i rfl
      exact (half_pos hM).not_ge (ge_of_tendsto ((hend i).mono_left (nhdsWithin_mono _
        fun w (hw : w ∈ C) => ⟨hw.1.1, hw.1.2 i⟩))
          (eventually_nhdsWithin_of_forall fun w hw => hw.2))
    exact ⟨⟨hz0, hzx⟩, ge_of_tendsto ((h.contDiffOn.continuousOn z ⟨hz0, hzx⟩).mono
      fun w (hw : w ∈ C) => hw.1) (eventually_nhdsWithin_of_forall fun w hw => hw.2)⟩
  -- the function with a term that grows away from the edge
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (f := fun z => fderivWithin ℝ ρ upperHalf z Complex.I / ρ z)
    ((((contDiffOn_fderivWithin h.contDiffOn_weight).continuousOn.clm_apply continuousOn_const).div
      h.contDiffOn_weight.continuousOn fun z hz => (h.weight_pos z hz).ne').mono fun z hz => hz.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₁ ⟨hz₁, half_le_self hM.le⟩)
  set e : ℂ → ℝ := fun z => Real.exp ((B + 1) * z.im)
  have he (z : ℂ) : HasFDerivAt e ((e z * (B + 1)) • Complex.imCLM) z := by
    simpa [smul_smul] using (Complex.imCLM.hasFDerivAt (x := z)).const_mul (B + 1) |>.exp
  obtain ⟨H, hH⟩ := hC.exists_bound_of_continuousOn (f := e) (by fun_prop)
  set ε := M / (4 * (|H| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεe (z : ℂ) (hz : z ∈ C) : ε * e z ≤ M / 4 := by
    have h1 := ((le_abs_self _).trans (hH z hz)).trans (le_abs_self H)
    have h2 : ε * (|H| + 1) = M / 4 := by rw [hε]; field_simp
    nlinarith
  obtain ⟨w, hw, hmax⟩ := hC.exists_isMaxOn ⟨z₁, hz₁, half_le_self hM.le⟩
    (f := fun z => f z + ε * e z) ((h.contDiffOn.continuousOn.mono fun z hz => hz.1).add
      (by fun_prop))
  have hfw : M / 2 < f w := by
    have h1 : M + ε * e z₁ ≤ f w + ε * e w := hmax ⟨hz₁, half_le_self hM.le⟩
    have h2 : 0 < ε * e z₁ := mul_pos hε0 (Real.exp_pos _)
    linarith [hεe w hw]
  have hn := puncturedHalf_mem_nhdsWithin hw.1
  have hloc : IsLocalMaxOn (fun z => f z + ε * e z) upperHalf w := by
    filter_upwards [hn, ((h.contDiffOn.continuousOn w hw.1).mono_of_mem_nhdsWithin
      hn).eventually_const_lt hfw] with z hz hz' using hmax ⟨hz, hz'.le⟩
  have hfd := ((h.contDiffOn w hw.1).mono_of_mem_nhdsWithin hn).differentiableWithinAt (by simp)
  have hgd := ((h.contDiffOn_conjugate w hw.1).mono_of_mem_nhdsWithin hn).differentiableWithinAt
    (by simp)
  rcases (show 0 ≤ w.im from hw.1.1).eq_or_lt with hw0 | hw0
  · -- on the edge
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, w = t := ⟨w.re, Complex.ext rfl hw0.symm⟩
    have h1 := (hedge t fun i hi => hw.1.2 i (congrArg _ hi)).resolve_left fun h0 => by
      rw [h0] at hfw
      linarith
    have h2 := (hgd.hasFDerivWithinAt.comp_hasDerivWithinAt t
      (Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt (s := univ)) fun s _ => by
        simp [upperHalf]).hasDerivAt univ_mem
    have h3 := h.fderivWithin_one hw.1
    rw [show fderivWithin ℝ g upperHalf t 1 = 0 from h2.unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq h1), zero_eq_mul,
      or_iff_right (h.weight_pos _ hw.1).ne'] at h3
    have h4 := hloc.hasFDerivWithinAt_nonpos (hfd.hasFDerivWithinAt.add
      ((he t).hasFDerivWithinAt.const_mul ε)) (y := Complex.I)
      (mem_posTangentConeAt_of_segment_subset
        ((convex_halfSpace_im_ge 0).segment_subset hw.1.1 (by simp)))
    have h5 : 0 < ε * (e t * (B + 1)) := by positivity
    simp [h3] at h4
    linarith
  · -- inside
    have hx : puncturedHalf x ∈ 𝓝 w := mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hw0) fun z => LinkDisc.mem_puncturedHalf_of_pos x
    have h2 := hloc.isLocalMax (mem_of_superset hx fun z hz => hz.1)
    have hfc : ContDiffAt ℝ 2 f w :=
      (h.contDiffOn.contDiffAt hx).of_le (WithTop.coe_le_coe.2 le_top)
    have hec : ContDiff ℝ 2 e := (contDiff_const.mul Complex.imCLM.contDiff).exp
    have hee : Δ e w = (B + 1) ^ 2 * e w := by
      have h1 : fderiv ℝ e = fun z => (e z * (B + 1)) • Complex.imCLM :=
        funext fun z => (he z).fderiv
      have h3 := ((he w).mul_const (B + 1)).smul_const Complex.imCLM
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_two_apply, h1, h3.fderiv]
      simp
      ring
    have h3 := h2.hasFDerivAt_eq_zero ((hfc.differentiableAt (by simp)).hasFDerivAt.add
      ((he w).const_mul ε))
    have hec' : ContDiffAt ℝ 2 (fun z => ε * e z) w := (contDiff_const.mul hec).contDiffAt
    have h4 : Δ (fun z => ε * e z) w = ε * ((B + 1) ^ 2 * e w) := by
      rw [← hee]
      exact InnerProductSpace.laplacian_smul ε hec.contDiffAt
    have h5 : Δ f w + ε * ((B + 1) ^ 2 * e w) ≤ 0 :=
      h4 ▸ hfc.laplacian_add hec' ▸ h2.laplacian_nonpos (hfc.add hec')
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h5
    simp only [iteratedFDeriv_two_apply] at h5
    have h6 := h.mul_laplacian hw0
    have hρ := h.weight_pos w hw.1
    have h7 := hB w hw
    rw [Compactness.fderivWithin_upperHalf hw0, Real.norm_eq_abs, abs_div, abs_of_pos hρ,
      div_le_iff₀ hρ] at h7
    have h8 : fderiv ℝ f w 1 = 0 := by simpa using DFunLike.congr_fun h3 1
    have h9 : fderiv ℝ f w Complex.I = -(ε * (e w * (B + 1))) :=
      eq_neg_of_add_eq_zero_left (by simpa using DFunLike.congr_fun h3 Complex.I)
    rw [h8, mul_zero, zero_add, h9] at h6
    have h10 : 0 < ε * e w := mul_pos hε0 (Real.exp_pos _)
    have h11 := mul_le_mul_of_nonneg_left h5 hρ.le
    change ρ w * (fderiv ℝ (fderiv ℝ f) w 1 1 +
      fderiv ℝ (fderiv ℝ f) w Complex.I Complex.I + _) ≤ _ at h11
    rw [mul_add, h6] at h11
    have h12 := mul_le_mul_of_nonneg_right ((neg_abs_le _).trans' (neg_le_neg h7))
      (mul_pos h10 (by linarith : 0 < B + 1)).le
    nlinarith [mul_pos h10 hρ]

/-- **Conjugate functions with mixed edges.**  If on each edge one of them is zero, and the first
tends to zero at the ends, then it is zero. -/
theorem eq_zero (hedge : ∀ t : ℝ, (∀ i, t ≠ x i) → f t = 0 ∨ ∀ᶠ s : ℝ in 𝓝 t, g s = 0)
    (htop : Tendsto (fun w => f (Complex.exp w)) (stripEnd 1) (𝓝 0))
    (hend : ∀ i, Tendsto (fun w => f (x i + Complex.exp w)) (stripEnd (-1)) (𝓝 0)) {z : ℂ}
    (hz : z ∈ puncturedHalf x) : f z = 0 := by
  have h1 : Tendsto f (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
    refine (htop.comp tendsto_log_infinity).congr' ?_
    filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
    rw [Function.comp_apply, Complex.exp_log hz]
  have h2 (i : Fin k) : Tendsto f (𝓝[upperHalf \ {(x i : ℂ)}] (x i)) (𝓝 0) := by
    refine ((hend i).comp (tendsto_log_sub (x i))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.comp_apply, Complex.exp_log (sub_ne_zero.2 hz.2), add_sub_cancel]
  refine le_antisymm (h.nonpos hedge h1 h2 hz) (neg_nonpos.1 (h.neg.nonpos (fun t ht => ?_)
    (neg_zero (G := ℝ) ▸ h1.neg) (fun i => neg_zero (G := ℝ) ▸ (h2 i).neg) hz))
  exact (hedge t ht).imp (fun h => by simp [h]) fun h => h.mono fun s hs => by simp [hs]

/-- The conjugate of zero is constant. -/
theorem exists_eq (h0 : ∀ z ∈ puncturedHalf x, f z = 0) :
    ∃ c, ∀ z ∈ puncturedHalf x, g z = c := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf x := fun z => LinkDisc.mem_puncturedHalf_of_pos x
  have h1 (z : ℂ) (hz : 0 < z.im) : fderiv ℝ g z = 0 := by
    have h2 : f =ᶠ[𝓝 z] fun _ => 0 := eventually_of_mem (hU.mem_nhds hz) fun w hw => h0 w (hsub hw)
    have h3 := h.fderiv_one z hz
    have h4 := h.fderiv_I z hz
    rw [h2.fderiv_eq, fderiv_const_apply, zero_apply, mul_zero] at h3 h4
    exact ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => by
      fin_cases i <;> simp [h3, h4])
  refine ⟨g Complex.I, EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) (g := fun _ => g Complex.I)
    (fun z hz => ?_) h.contDiffOn_conjugate.continuousOn continuousOn_const hsub fun z hz => ?_⟩
  · exact hU.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_halfSpace_im_gt 0).isPreconnected
      ((h.contDiffOn_conjugate.mono hsub).differentiableOn (by simp)) h1 hz (by simp)
  · rw [Complex.closure_setOfPred_lt_im]
    exact hz.1

end IsConjugate

end KnotContact
