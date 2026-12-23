/-
Maps of the strip to the plane that keep the orientation.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps of the strip to the plane that keep the orientation

A bounded map of the strip to the plane of finite Dirichlet integral has one edge on each axis.
Then the integral of its Jacobian is zero, so the Jacobian is zero if it is nowhere negative.

This gives a maximum principle.  Let the map keep the orientation and be constant to first order
where its Jacobian vanishes.  Its imaginary part is then at most the bound that it has on the edges:
the composite with `x + i y ↦ φ (y) exp (-i x)`, where `φ` vanishes up to the bound and grows after
it, vanishes on the edges.

## Main results

* `FurtherProofs.FloerNaturality.eqOn_jacobian_zero`: the Jacobian is zero.
* `FurtherProofs.FloerNaturality.im_le_of_jacobian`: the maximum principle.
-/

open Set Filter MeasureTheory FloerAnalysis FloerAnalysis.Pinch
open scoped ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The closed strip is a neighbourhood of each point of the open one. -/
theorem strip_mem_nhds {z : ℝ × ℝ} (hz : z ∈ openStrip) : Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    (prod_mono Ioo_subset_Icc_self subset_rfl)

/-- A function on the strip without derivative is constant. -/
theorem strip_eq_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ))
    (hd : ∀ z ∈ openStrip, HasFDerivAt g (0 : ℝ × ℝ →L[ℝ] E) z) {z w : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    g z = g w := by
  have hmid : ((1 / 2, 0) : ℝ × ℝ) ∈ openStrip := ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  have h : EqOn g (fun _ => g (1 / 2, 0)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine EqOn.of_subset_closure (s := openStrip) (fun z hz => ?_) hg continuousOn_const
      (prod_mono Ioo_subset_Icc_self subset_rfl) ?_
    · exact (isOpen_Ioo.prod isOpen_univ).is_const_of_fderiv_eq_zero
        (isPreconnected_Ioo.prod isPreconnected_univ)
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hd z hz).fderiv) hz hmid
    · rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  exact (h hz).trans (h hw).symm

/-- **The Jacobian is zero** for a bounded map of finite Dirichlet integral with one edge on each
axis, if it is nowhere negative. -/
theorem eqOn_jacobian_zero {F : ℝ × ℝ → ℂ} (hs : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0) {M : ℝ}
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F z‖ ≤ M)
    (hfin : ∫⁻ z in openStrip, ENNReal.ofReal (sqLength F z) ≠ ⊤)
    (hjac : ∀ z ∈ openStrip, 0 ≤ jacobian F z) : EqOn (jacobian F) 0 openStrip := by
  have hopen : IsOpen openStrip := isOpen_Ioo.prod isOpen_univ
  have hcont : ContinuousOn (jacobian F) openStrip := by
    have h := (hs.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).continuousOn_fderiv_of_isOpen
      hopen (by norm_num)
    have h1 : ∀ u : ℝ × ℝ, ContinuousOn (fun q => fderiv ℝ F q u) openStrip := fun u =>
      h.clm_apply continuousOn_const
    exact ((Complex.continuous_re.comp_continuousOn (h1 _)).mul
      (Complex.continuous_im.comp_continuousOn (h1 _))).sub
        ((Complex.continuous_re.comp_continuousOn (h1 _)).mul
          (Complex.continuous_im.comp_continuousOn (h1 _)))
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen hcont continuousOn_const
  exact (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hopen.measurableSet).2
    (Eventually.of_forall hjac)) ((integrableOn_sqLength hfin).mono'
      (hcont.aestronglyMeasurable hopen.measurableSet)
      (Eventually.of_forall (abs_jacobian_le F)))).1
    (integral_jacobian_eq_zero finite_empty (empty_subset _) hs.continuousOn
      (hs.mono inter_subset_left) h₀ h₁ hM hfin)

/-- The map `x + i y ↦ φ (y) exp (-i x)`, for a function `φ` that vanishes up to zero. -/
def polarFold (w : ℂ) : ℂ := (expNegInvGlue w.im : ℂ) * Complex.exp (-w.re * Complex.I)

/-- It is smooth. -/
theorem contDiff_polarFold : ContDiff ℝ ∞ polarFold :=
  (Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp Complex.imCLM.contDiff)).mul
    (((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).neg.mul contDiff_const).cexp)

/-- The derivative of the function `φ`. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The derivative of the map. -/
theorem fderiv_polarFold (w v : ℂ) : fderiv ℝ polarFold w v =
    Complex.exp (-w.re * Complex.I) * ((w.im⁻¹ ^ 2 * expNegInvGlue w.im * v.im : ℝ) -
      (expNegInvGlue w.im * v.re : ℝ) * Complex.I) := by
  have h1 : HasFDerivAt (fun w : ℂ => ((expNegInvGlue w.im : ℝ) : ℂ)) _ w :=
    Complex.ofRealCLM.hasFDerivAt.comp w
      ((hasDerivAt_expNegInvGlue w.im).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt)
  have h2 : HasFDerivAt (fun w : ℂ => Complex.exp (-w.re * Complex.I)) _ w :=
    ((Complex.ofRealCLM.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt).neg.mul_const Complex.I).cexp
  rw [show fderiv ℝ polarFold w = _ from (h1.mul h2).fderiv]
  simp
  ring

/-- The Jacobian of the composite. -/
theorem jacobian_polarFold_comp {V : ℝ × ℝ → ℂ} {z : ℝ × ℝ} (hV : DifferentiableAt ℝ V z) :
    jacobian (polarFold ∘ V) z = ((V z).im⁻¹ * expNegInvGlue (V z).im) ^ 2 * jacobian V z := by
  have hd : ∀ u : ℝ × ℝ, fderiv ℝ (polarFold ∘ V) z u = _ := fun u =>
    (DFunLike.congr_fun (fderiv_comp z (contDiff_polarFold.differentiable (by simp) _) hV) u).trans
      (fderiv_polarFold (V z) (fderiv ℝ V z u))
  have hc : ∀ a b c : ℂ, ‖c‖ = 1 → (c * a).re * (c * b).im - (c * b).re * (c * a).im =
      a.re * b.im - b.re * a.im := fun a b c hc => by
    have h1 : c.re * c.re + c.im * c.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
    simp only [Complex.mul_re, Complex.mul_im]
    linear_combination (a.re * b.im - b.re * a.im) * h1
  have hn : ‖Complex.exp (-(V z).re * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [jacobian, jacobian, partialS, partialT, hd, hd, hc _ _ _ hn]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **The maximum principle.** -/
theorem im_le_of_jacobian {V : ℝ × ℝ → ℂ} (hs : ContDiffOn ℝ 2 V (Icc (0 : ℝ) 1 ×ˢ univ)) {M : ℝ}
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖V z‖ ≤ M)
    (hfin : ∫⁻ z in openStrip, ENNReal.ofReal (sqLength V z) ≠ ⊤)
    (hjac : ∀ z ∈ openStrip, 0 ≤ jacobian V z ∧ (jacobian V z = 0 → fderiv ℝ V z = 0))
    {a : ℝ} (hedge : ∀ t : ℝ, (V (0, t)).im ≤ a ∧ (V (1, t)).im ≤ a) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (V z).im ≤ a := by
  set W : ℝ × ℝ → ℂ := fun z => V z - a * Complex.I with hW
  have hWim : ∀ z, (W z).im = (V z).im - a := fun z => by simp [hW]
  have hWs : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1 ×ˢ univ) := hs.sub contDiffOn_const
  have hWf : ∀ z, fderiv ℝ W z = fderiv ℝ V z := fun z => fderiv_sub_const _
  have hWd : ∀ z ∈ openStrip, DifferentiableAt ℝ W z := fun z hz =>
    (hWs.contDiffAt (strip_mem_nhds hz)).differentiableAt (by simp)
  have hFjac : ∀ z ∈ openStrip, jacobian (polarFold ∘ W) z =
      ((W z).im⁻¹ * expNegInvGlue (W z).im) ^ 2 * jacobian V z := fun z hz => by
    rw [jacobian_polarFold_comp (hWd z hz), jacobian, jacobian, partialS, partialT, partialS,
      partialT, hWf]
  have hFd : ∀ z ∈ openStrip, ∀ u,
      fderiv ℝ (polarFold ∘ W) z u = fderiv ℝ polarFold (W z) (fderiv ℝ V z u) := fun z hz u => by
    rw [fderiv_comp z (contDiff_polarFold.differentiable (by simp) _) (hWd z hz), hWf]
    rfl
  have hF0 : ∀ z, (V z).im ≤ a → (polarFold ∘ W) z = 0 := fun z hz => by
    simp [polarFold, expNegInvGlue.zero_of_nonpos ((hWim z).trans_le (sub_nonpos.2 hz))]
  have hWM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), W z ∈ Metric.closedBall (0 : ℂ) (M + |a|) :=
    fun z hz => by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add (hM z hz) (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (M + |a|)).exists_bound_of_continuousOn
    contDiff_polarFold.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (M + |a|)).exists_bound_of_continuousOn
    (contDiff_polarFold.continuous_fderiv (by simp)).continuousOn
  have hzero : EqOn (jacobian (polarFold ∘ W)) 0 openStrip := by
    refine eqOn_jacobian_zero ((contDiff_infty.1 contDiff_polarFold 2).comp_contDiffOn hWs)
      (fun t => by rw [hF0 _ (hedge t).1]; rfl) (fun t => by rw [hF0 _ (hedge t).2]; rfl)
      (fun z hz => hM₀ _ (hWM z hz))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M₁ ^ 2)) hfin) ?_)
      fun z hz => by rw [hFjac z hz]; exact mul_nonneg (sq_nonneg _) (hjac z hz).1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (isOpen_Ioo.prod isOpen_univ).measurableSet fun z hz => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := fun u => (fderiv ℝ polarFold (W z)).le_of_opNorm_le
      (hM₁ _ (hWM z (mem_of_mem_nhds (strip_mem_nhds hz)))) (fderiv ℝ V z u)
    rw [sqLength, sqLength, partialS, partialT, hFd z hz, hFd z hz, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h1 _) 2)
  -- the height above the bound is constant
  intro z hz
  have h1 := strip_eq_of_hasFDerivAt_zero (g := fun z => expNegInvGlue (W z).im)
    ((expNegInvGlue.contDiff (n := 0)).continuous.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn hWs.continuousOn)) (fun z hz => by
        refine ((hasDerivAt_expNegInvGlue (W z).im).comp_hasFDerivAt z
          (Complex.imCLM.hasFDerivAt.comp z (hWd z hz).hasFDerivAt)).congr_fderiv ?_
        rcases le_or_gt (W z).im 0 with h0 | h0
        · rw [expNegInvGlue.zero_of_nonpos h0, mul_zero, zero_smul]
        · have h1 := hzero hz
          rw [hFjac z hz, Pi.zero_apply, mul_eq_zero, or_iff_right (pow_ne_zero 2 (mul_ne_zero
            (inv_ne_zero h0.ne') (expNegInvGlue.pos_of_pos h0).ne'))] at h1
          rw [hWf, (hjac z hz).2 h1, ContinuousLinearMap.comp_zero, smul_zero])
    hz (w := (0, 0)) ⟨by simp, mem_univ _⟩
  have h2 := expNegInvGlue.zero_iff_nonpos.1 (h1.trans (expNegInvGlue.zero_of_nonpos
    ((hWim _).trans_le (sub_nonpos.2 (hedge 0).1))))
  rwa [hWim, sub_nonpos] at h2

end FurtherProofs.FloerNaturality
