/-
Holomorphic functions on the strip with given imaginary part on the edges.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Dbar
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Decay
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Dirichlet problem on the strip

On the strip `0 ≤ im w ≤ π` there is a holomorphic function that is real on the lower edge and has a
given imaginary part on the upper one, if this tends exponentially to constants at the ends.  Near
the ends the function is linear, up to an error that decays.

## Main results

* `KnotContact.exists_holomorphic_of_edge`: this statement.
* `KnotContact.im_le_of_edges`: the maximum principle for imaginary parts.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- If `m` tends to constants `c` at the ends, then there is a function with the imaginary part
`im w / π * m w` that is linear near the ends, up to errors that decay. -/
theorem exists_first_guess {m : ℂ → ℝ} (hm : ContDiffOn ℝ ∞ m endStrip) {c : ℝ → ℝ}
    (hc : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsExpDecaying σ fun w => m w - c σ) :
    ∃ q : ℂ → ℂ, ContDiffOn ℝ ∞ q endStrip ∧ (∀ w, (q w).im = w.im / Real.pi * m w) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsExpDecaying σ fun w => q w - (c σ / Real.pi : ℝ) * w := by
  set P : ℝ → ℝ := fun x =>
    (c (-1) + (c 1 - c (-1)) * Real.smoothTransition x) * x / Real.pi with hP
  have hPσ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) (hx : 1 ≤ σ * x) : P x = c σ / Real.pi * x := by
    rcases hσ with rfl | rfl
    · simp only [hP, Real.smoothTransition.one_of_one_le (by simpa using hx)]
      ring
    · simp only [hP, Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0)]
      ring
  have hre {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}
      (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun w => (f w : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  refine ⟨fun w => (P w.re : ℂ) + Complex.I * (w.im / Real.pi * m w : ℝ), ?_, fun w => ?_,
    fun σ hσ => isExpDecaying_of_comp (hc σ hσ) (hm.sub contDiffOn_const) isOpen_univ (mem_univ _)
      (Φ := fun p => Complex.I * (p.1 / Real.pi * p.2 : ℝ)) (R := 1) ?_ (by simp)
      fun w hw hr => ⟨mem_univ _, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ P := ((contDiff_const.add
      (contDiff_const.mul Real.smoothTransition.contDiff)).mul contDiff_id).div_const _
    exact (hre (h1.comp Complex.reCLM.contDiff).contDiffOn).add
      (contDiffOn_const.mul (hre ((Complex.imCLM.contDiff.div_const _).contDiffOn.mul hm)))
  · simp
  · exact contDiffOn_const.mul (hre ((contDiff_fst.div_const _).mul contDiff_snd).contDiffOn)
  · simp only [hPσ hσ _ hr]
    push_cast
    linear_combination (c σ / Real.pi : ℂ) * Complex.re_add_im w

/-- **The maximum principle** for the imaginary part of a holomorphic function on the strip that is
bounded near the ends. -/
theorem im_le_of_edges {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (Complex.im ⁻¹' Ioo 0 Real.pi))
    {B C R : ℝ} (h0 : ∀ w, w.im = 0 → (g w).im ≤ C) (h1 : ∀ w, w.im = Real.pi → (g w).im ≤ C)
    (hB : ∀ w ∈ endStrip, R ≤ |w.re| → (g w).im ≤ B) {w : ℂ} (hw : w ∈ endStrip) :
    (g w).im ≤ C := by
  have hn (w : ℂ) : ‖Complex.exp (-Complex.I * g w)‖ = Real.exp (g w).im := by
    rw [Complex.norm_exp]
    simp
  have := PhragmenLindelof.horizontal_strip (a := 0) (b := Real.pi) (C := Real.exp C) (z := w)
    (f := fun w => Complex.exp (-Complex.I * g w))
    ⟨(hg.1.const_mul _).cexp, (continuousOn_const.mul hg.2).cexp⟩
    ⟨0, div_pos Real.pi_pos (by rw [sub_zero]; exact Real.pi_pos), 0, ?_⟩
    (fun w hw => by rw [hn]; exact Real.exp_le_exp.2 (h0 w hw))
    (fun w hw => by rw [hn]; exact Real.exp_le_exp.2 (h1 w hw)) hw.1 hw.2
  · rwa [hn, Real.exp_le_exp] at this
  · refine Asymptotics.IsBigO.of_bound (Real.exp B) ?_
    rw [Filter.eventually_inf_principal]
    refine ((Filter.eventually_ge_atTop R).comap _).mono fun w hr hw => ?_
    rw [hn, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
    exact hB w ⟨hw.1.le, hw.2.le⟩ hr

/-- A smooth solution of the Cauchy-Riemann equation is holomorphic inside the strip. -/
theorem differentiableAt_of_dbar {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g endStrip) {w : ℂ}
    (hw : endStrip ∈ nhds w) (h : fderivWithin ℝ g endStrip w 1 +
      Complex.I * fderivWithin ℝ g endStrip w Complex.I = 0) : DifferentiableAt ℂ g w := by
  rw [fderivWithin_of_mem_nhds hw] at h
  refine differentiableAt_complex_iff_differentiableAt_real.2
    ⟨(hg.contDiffAt hw).differentiableAt (by simp), ?_⟩
  rw [smul_eq_mul]
  linear_combination -Complex.I * h + fderiv ℝ g w Complex.I * Complex.I_sq

theorem endStrip_mem_nhds {w : ℂ} (hw : w ∈ Complex.im ⁻¹' Ioo 0 Real.pi) : endStrip ∈ nhds w :=
  Filter.mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hw)
    fun _ hw => ⟨hw.1.le, hw.2.le⟩

/-- A smooth solution of the Cauchy-Riemann equation, continuous on the closed strip. -/
theorem diffContOnCl_of_dbar {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g endStrip)
    (h : ∀ w ∈ endStrip, fderivWithin ℝ g endStrip w 1 +
      Complex.I * fderivWithin ℝ g endStrip w Complex.I = 0) :
    DiffContOnCl ℂ g (Complex.im ⁻¹' Ioo 0 Real.pi) :=
  ⟨fun w hw => (differentiableAt_of_dbar hg (endStrip_mem_nhds hw)
    (h w ⟨hw.1.le, hw.2.le⟩)).differentiableWithinAt, by rw [closure_strip]; exact hg.continuousOn⟩

/-- **Holomorphic functions with given imaginary part on the edges.** -/
theorem exists_holomorphic_of_edge {m : ℂ → ℝ} (hm : ContDiffOn ℝ ∞ m endStrip) {c : ℝ → ℝ}
    (hc : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsExpDecaying σ fun w => m w - c σ) {C : ℝ}
    (hC : ∀ w ∈ endStrip, m w ∈ Icc 0 C) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g endStrip ∧ (∀ w ∈ endStrip, (g w).im ∈ Icc 0 C) ∧
      (∀ w ∈ endStrip, fderivWithin ℝ g endStrip w 1 +
        Complex.I * fderivWithin ℝ g endStrip w Complex.I = 0) ∧
      (∀ x : ℝ, (g x).im = 0 ∧ (g (x + Real.pi * Complex.I)).im = m (x + Real.pi * Complex.I)) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∃ k : ℝ, IsExpDecaying σ fun w => g w - ((c σ / Real.pi : ℝ) * w + k) := by
  obtain ⟨q, hq, hqi, hqd⟩ := exists_first_guess hm hc
  set f : ℂ → ℂ := fun w => fderivWithin ℝ q endStrip w 1 +
    Complex.I * fderivWithin ℝ q endStrip w Complex.I with hf
  have hfs : ContDiffOn ℝ ∞ f endStrip := by
    have h1 := hq.fderivWithin uniqueDiffOn_endStrip (m := ∞) (by simp)
    exact (h1.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h1.clm_apply contDiffOn_const))
  have hfd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsExpDecaying σ f := by
    have h1 : ContDiffOn ℝ ∞ (fun w => q w - (c σ / Real.pi : ℝ) * w) endStrip :=
      hq.sub (contDiffOn_const.mul contDiffOn_id)
    refine isExpDecaying_of_comp (hqd σ hσ).fderivWithin
      (h1.fderivWithin uniqueDiffOn_endStrip (by simp)) isOpen_univ (mem_univ _)
      (Φ := fun p => p.2 1 + Complex.I * p.2 Complex.I) (R := 0) (by fun_prop) (by simp)
      fun w hw _ => ⟨mem_univ _, ?_⟩
    have h2 : HasFDerivWithinAt (fun w => q w - (c σ / Real.pi : ℝ) * w) _ endStrip w :=
      ((hq w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt.fun_sub
        ((hasFDerivWithinAt_id w endStrip).const_mul ((c σ / Real.pi : ℝ) : ℂ))
    rw [h2.fderivWithin (uniqueDiffOn_endStrip w hw)]
    simp only [hf, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    linear_combination ((c σ / Real.pi : ℝ) : ℂ) * Complex.I_sq
  obtain ⟨G, hG, hGf, hGr, c₁, c₂, hc₁, hc₂⟩ := exists_dbar_eq hfs (hfd (Or.inl rfl))
    (hfd (Or.inr rfl))
  have hcr : ∀ w ∈ endStrip, fderivWithin ℝ (fun w => q w - G w) endStrip w 1 +
      Complex.I * fderivWithin ℝ (fun w => q w - G w) endStrip w Complex.I = 0 := fun w hw => by
    have h1 := (hq w hw).differentiableWithinAt (by simp)
    have h2 := (hG w hw).differentiableWithinAt (by simp)
    rw [fderivWithin_fun_sub (uniqueDiffOn_endStrip w hw) h1 h2]
    have h3 := hGf w hw
    simp only [sub_apply]
    rw [hf] at h3
    linear_combination -h3
  have hlow (x : ℝ) : (q x - G x).im = 0 := by simp [hqi, (hGr x).1]
  have hup (x : ℝ) : (q (x + Real.pi * Complex.I) - G (x + Real.pi * Complex.I)).im =
      m (x + Real.pi * Complex.I) := by simp [hqi, (hGr x).2, Real.pi_ne_zero]
  have hGd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ k : ℝ, IsExpDecaying σ fun w => G w - k := by
    rcases hσ with rfl | rfl
    exacts [⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩]
  refine ⟨fun w => q w - G w, hq.sub hG, fun w hw => ?_, hcr, fun x => ⟨hlow x, hup x⟩,
    fun σ hσ => ?_⟩
  · obtain ⟨k₁, hk₁⟩ := hGd (Or.inl rfl)
    obtain ⟨k₂, hk₂⟩ := hGd (Or.inr rfl)
    obtain ⟨B₁, R₁, hB₁⟩ := hk₁.exists_norm_le
    obtain ⟨B₂, R₂, hB₂⟩ := hk₂.exists_norm_le
    have hB (w : ℂ) (hw : w ∈ endStrip) (hr : max R₁ R₂ ≤ |w.re|) : |(G w).im| ≤ max B₁ B₂ := by
      rw [max_le_iff] at hr
      rcases le_total 0 w.re with h0 | h0
      · have h1 := (Complex.abs_im_le_norm _).trans (hB₁ w hw (by
          rw [one_mul, ← abs_of_nonneg h0]; exact hr.1))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      · have h1 := (Complex.abs_im_le_norm _).trans (hB₂ w hw (by
          rw [neg_one_mul, ← abs_of_nonpos h0]; exact hr.2))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
        exact h1.trans (le_max_right _ _)
    have hqC (w : ℂ) (hw : w ∈ endStrip) : (q w).im ∈ Icc 0 C := by
      rw [hqi]
      have h1 := hC w hw
      have h2 : w.im / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 hw.2
      have h3 : 0 ≤ w.im / Real.pi := div_nonneg hw.1 Real.pi_pos.le
      exact ⟨mul_nonneg h3 h1.1, (mul_le_of_le_one_left h1.1 h2).trans h1.2⟩
    have hw0 {w : ℂ} (hw : w.im = 0) : (w.re : ℂ) = w := Complex.ext rfl hw.symm
    have hw1 {w : ℂ} (hw : w.im = Real.pi) : (w.re + Real.pi * Complex.I : ℂ) = w :=
      Complex.ext (by simp) (by simp [hw])
    have hd := diffContOnCl_of_dbar (hq.sub hG) hcr
    constructor
    · have h1 := im_le_of_edges (g := fun w => -(q w - G w)) (C := 0) (B := max B₁ B₂)
        (R := max R₁ R₂) hd.neg (fun w hw => ?_) (fun w hw => ?_) (fun w hw hr => ?_) hw
      · simpa using h1
      · rw [← hw0 hw, Complex.neg_im, hlow, neg_zero]
      · rw [← hw1 hw, Complex.neg_im, hup, neg_nonpos]
        exact (hC _ (by simp [endStrip, Real.pi_pos.le])).1
      · rw [Complex.neg_im, Complex.sub_im]
        linarith [(hqC w hw).1, (abs_le.1 (hB w hw hr)).2]
    · refine im_le_of_edges (B := C + max B₁ B₂) (R := max R₁ R₂) hd (fun w hw => ?_)
        (fun w hw => ?_) (fun w hw hr => ?_) hw
      · rw [← hw0 hw, hlow]
        exact (hC 0 (by simp [endStrip, Real.pi_pos.le])).1.trans (hC 0 (by
          simp [endStrip, Real.pi_pos.le])).2
      · rw [← hw1 hw, hup]
        exact (hC _ (by simp [endStrip, Real.pi_pos.le])).2
      · rw [Complex.sub_im]
        linarith [(hqC w hw).2, (abs_le.1 (hB w hw hr)).1]
  · obtain ⟨k, hk⟩ := hGd hσ
    have h1 : ContDiffOn ℝ ∞ (fun w => q w - (c σ / Real.pi : ℝ) * w) endStrip :=
      hq.sub (contDiffOn_const.mul contDiffOn_id)
    have h2 : ContDiffOn ℝ ∞ (fun w => G w - k) endStrip := hG.sub contDiffOn_const
    refine ⟨-k, isExpDecaying_of_comp (isExpDecaying_prodMk (hqd σ hσ) hk h1 h2) (h1.prodMk h2)
      isOpen_univ (mem_univ _) (Φ := fun p => p.2.1 - p.2.2) (R := 0) (by fun_prop) (by simp)
      fun w _ _ => ⟨mem_univ _, ?_⟩⟩
    push_cast
    ring

end KnotContact

end
