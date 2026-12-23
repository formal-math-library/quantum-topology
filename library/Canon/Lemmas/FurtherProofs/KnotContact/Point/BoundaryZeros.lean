/-
Zeros of holomorphic functions at the boundary of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Quotient
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zeros at the boundary

A holomorphic function on the half plane whose boundary values keep off a half line does not meet
this half line inside either.  At a zero on the boundary its argument grows from the right to the
left.

## Main results

* `KnotContact.IsHalfPlaneFun.mem_slitPlane`: the values inside.
* `KnotContact.IsHalfPlaneFun.false_of_slope`: the arguments next to a zero on the boundary.
-/

open Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

/-- A function on the half plane whose boundary values are zero or not on the negative half line
takes no other values inside. -/
theorem IsHalfPlaneFun.mem_slitPlane {f : ℂ → ℂ} {l : ℂ} (h : IsHalfPlaneFun f l)
    (h0 : ∀ s : ℝ, f s = 0 ∨ f s ∈ Complex.slitPlane) (hl : l ∈ Complex.slitPlane) {z : ℂ}
    (hz : 0 < z.im) : f z ∈ Complex.slitPlane := by
  have hadd {w : ℂ} (hw : w = 0 ∨ w ∈ Complex.slitPlane) {t : ℝ} (ht : 0 < t) :
      w + t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    rw [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    obtain rfl | hw | hw := hw
    exacts [.inl (by simpa using ht), .inl (add_pos hw ht), .inr hw]
  have key {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ upperHalf) : f z + t ≠ 0 := by
    have h1 : IsHalfPlaneFun (fun z => f z + t) (l + t) := ⟨h.continuousOn.add continuousOn_const,
      h.differentiableOn.add_const _, h.tendsto.add_const _⟩
    have h2 (s : ℝ) := hadd (h0 s) ht
    have h3 := hadd (.inr hl) ht
    obtain ⟨N, hN, hN0⟩ := h1.exists_turn (Complex.slitPlane_ne_zero h3) fun s =>
      Complex.slitPlane_ne_zero (h2 s)
    have h4 := hN.eq (hasTurn_zero h1.continuous_real h2 h3 h1.tendsto_atBot h1.tendsto_atTop)
    exact hN0 (by simpa using h4) z hz
  have hU : IsOpen {z : ℂ | 0 < z.im} := Complex.continuous_im.isOpen_preimage _ isOpen_Ioi
  have hne : f z ≠ 0 := fun h1 => by
    obtain ⟨w, hw⟩ | h2 := (h.differentiableOn.analyticOnNhd hU).is_constant_or_isOpen
      (convex_halfSpace_im_gt 0).isPreconnected
    · refine Complex.slitPlane_ne_zero hl (tendsto_nhds_unique (h.tendsto.comp (tendsto_inf.2
        ⟨?_, tendsto_principal.2 ?_⟩ : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop _)) ?_)
      · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with t ht using mem_upperHalf_of_pos (by simpa)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact h1.symm.trans ((hw z hz).trans (hw _ (by simpa)).symm)
    · have h3 := (h2 _ subset_rfl hU).mem_nhds ⟨z, hz, h1⟩
      have h4 : Tendsto (fun t : ℝ => (-t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((h4.eventually h3).and self_mem_nhdsWithin).exists
      exact key ht (mem_upperHalf_of_pos hy) (by simp [hyt])
  by_contra h1
  rw [Complex.mem_slitPlane_iff] at h1
  push Not at h1
  refine key (t := -(f z).re) ?_ (mem_upperHalf_of_pos hz) (Complex.ext (by simp) (by simp [h1.2]))
  exact neg_pos.2 (lt_of_le_of_ne h1.1 fun h2 => hne (Complex.ext h2 h1.2))

/-- A function with positive real part on the half plane that vanishes at a boundary point has
imaginary parts that are greater on the left of it than on the right. -/
private theorem exists_im_lt {G : ℂ → ℂ} {x : ℝ} (hc : ContinuousOn G upperHalf)
    (hd : DifferentiableOn ℂ G {z | 0 < z.im}) (h0 : G x = 0) (hre : ∀ z, 0 < z.im → 0 < (G z).re)
    {r : ℝ} (hr : 0 < r) : ∃ t ∈ Ioc 0 r, (G (x + t : ℝ)).im < (G (x - t : ℝ)).im := by
  by_contra! him
  -- polar coordinates
  let E (x' y : ℝ) : ℂ := x + Complex.exp (x' + y * Complex.I)
  have hE (x' y : ℝ) : (E x' y).im = Real.exp x' * Real.sin y := by simp [E, Complex.exp_im]
  have hmem {x' y : ℝ} (hy : y ∈ Icc 0 Real.pi) : E x' y ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, hE]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  have hmem' {x' y : ℝ} (hy : y ∈ Ioo 0 Real.pi) : 0 < (E x' y).im := by
    rw [hE]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
  have hcy (x' : ℝ) : ContinuousOn (fun y : ℝ => G (E x' y)) (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact hc.comp (by fun_prop) fun y hy => hmem hy
  have hcx {y : ℝ} (hy : y ∈ Icc 0 Real.pi) : Continuous fun x' : ℝ => G (E x' y) :=
    hc.comp_continuous (by fun_prop) fun x' => hmem hy
  have hrect {x₁ : ℝ} (hx : x₁ ≤ Real.log r) : (∫ y in (0 : ℝ)..Real.pi, G (E (Real.log r) y)).re ≤
      (∫ y in (0 : ℝ)..Real.pi, G (E x₁ y)).re := by
    have h1 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (fun z => G (x + Complex.exp z)) (x₁ : ℂ) (Real.log r + Real.pi * Complex.I)
      (hc.comp (by fun_prop) fun z hz => ?_) (hd.comp (by fun_prop) fun z hz => ?_)
    · have h2 := congrArg Complex.im h1
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        smul_eq_mul, Complex.sub_im, Complex.mul_im, zero_mul, one_mul, Complex.zero_im] at h2
      have h3 : (∫ x' in x₁..Real.log r, G (E x' Real.pi)).im ≤
          (∫ x' in x₁..Real.log r, G (E x' 0)).im := by
        have h4 := hcx (y := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
        have h5 := hcx (y := 0) ⟨le_rfl, Real.pi_pos.le⟩
        rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h4.intervalIntegrable _ _),
          ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h5.intervalIntegrable _ _)]
        refine intervalIntegral.integral_mono_on hx
          ((Complex.imCLM.continuous.comp h4).intervalIntegrable _ _)
          ((Complex.imCLM.continuous.comp h5).intervalIntegrable _ _) fun x' hx => ?_
        have h6 := him (Real.exp x') ⟨Real.exp_pos _, (Real.le_log_iff_exp_le hr).1 hx.2⟩
        simpa [E, Complex.exp_add, Complex.exp_pi_mul_I, sub_eq_add_neg] using h6
      linarith
    · rw [Complex.mem_reProdIm] at hz
      simp only [Complex.ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add, uIcc_of_le Real.pi_pos.le] at hz
      rw [← Complex.re_add_im z]
      exact hmem hz.2
    · rw [Complex.mem_reProdIm] at hz
      simp only [Complex.ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add, min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hz
      rw [← Complex.re_add_im z]
      exact hmem' hz.2
  have hpos : 0 < (∫ y in (0 : ℝ)..Real.pi, G (E (Real.log r) y)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (hcy _).intervalIntegrable]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (Complex.reCLM.continuous.comp_continuousOn (hcy _)).intervalIntegrable
      (fun y hy => hre _ (hmem' hy)) Real.pi_pos
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousOn_iff.1 hc x (ofReal_mem_upperHalf x) _
    (div_pos hpos (by positivity : (0 : ℝ) < 2 * Real.pi))
  obtain ⟨x', hx, hx'⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const hδ).and
    (eventually_le_atBot (Real.log r))).exists
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (f := fun y : ℝ => G (E x' y)) fun y hy => by
      rw [uIoc_of_le Real.pi_pos.le] at hy
      have h2 := h1 (E x' y) (hmem (Ioc_subset_Icc_self hy)) (by
        simpa [E, dist_eq_norm, Complex.norm_exp] using hx)
      rw [h0, dist_zero_right] at h2
      exact h2.le
  rw [sub_zero, abs_of_pos Real.pi_pos, div_mul_eq_mul_div, mul_div_mul_right _ _ Real.pi_ne_zero]
    at h2
  linarith [(hrect hx').trans ((Complex.re_le_norm _).trans h2)]

/-- **Arguments next to a zero on the boundary.**  The boundary values do not meet the negative half
line.  Then they cannot be below a line through the origin on the left of a zero and above it on the
right, both in the right half plane. -/
theorem IsHalfPlaneFun.false_of_slope {f : ℂ → ℂ} {l : ℂ} (h : IsHalfPlaneFun f l)
    (h0 : ∀ s : ℝ, f s = 0 ∨ f s ∈ Complex.slitPlane) (hl : l ∈ Complex.slitPlane) {x k : ℝ}
    (hx : f x = 0)
    (hleft : ∀ᶠ y : ℝ in 𝓝[<] x, f y = 0 ∨ 0 < (f y).re ∧ (f y).im ≤ k * (f y).re)
    (hright : ∀ᶠ y : ℝ in 𝓝[>] x, f y = 0 ∨ 0 < (f y).re ∧ k * (f y).re ≤ (f y).im) : False := by
  have hin {z : ℂ} (hz : 0 < z.im) := h.mem_slitPlane h0 hl hz
  have hmem {z : ℂ} (hz : z ∈ upperHalf) : 0 ≤ (f z).re ∨ (f z).im ≠ 0 := by
    obtain h1 | h1 : f z = 0 ∨ f z ∈ Complex.slitPlane := by
      rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h1 | h1
      · rw [← show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simpa using h1)]
        exact h0 z.re
      · exact .inr (hin h1)
    · simp [h1]
    · exact (Complex.mem_slitPlane_iff.1 h1).imp_left le_of_lt
  set G : ℂ → ℂ := fun z => Complex.exp (-(Real.arctan k / 4) * Complex.I) * f z ^ (1 / 4 : ℂ)
  have hval {z : ℂ} (hz : f z ≠ 0) : G z = Real.exp (Real.log ‖f z‖ / 4) *
      Complex.exp ((((f z).arg - Real.arctan k) / 4 : ℝ) * Complex.I) := by
    change Complex.exp _ * _ ^ _ = _
    rw [Complex.cpow_def_of_ne_zero hz, Complex.log, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have harg {z : ℂ} (hz : 0 < z.re) : z.arg = Real.arctan (z.im / z.re) ∧ z ≠ 0 :=
    ⟨(Real.arctan_eq_of_tan_eq (Complex.tan_arg z)
      (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hz)))).symm,
      fun h1 => by simp [h1] at hz⟩
  have hG0 {z : ℂ} (hz : f z = 0) : G z = 0 := by simp [G, hz]
  have hsub : Tendsto (fun t => x - t) (𝓝[>] 0) (𝓝[<] x) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (sub_zero x)), by
        filter_upwards [self_mem_nhdsWithin] with t ht using sub_lt_self x ht⟩
  have hadd : Tendsto (fun t => x + t) (𝓝[>] 0) (𝓝[>] x) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (add_zero x)), by
        filter_upwards [self_mem_nhdsWithin] with t ht using lt_add_of_pos_right x ht⟩
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hsub.eventually hleft).and (hadd.eventually hright))
  have hre (z : ℂ) (hz : 0 < z.im) : 0 < (G z).re := by
    have h1 := Complex.neg_pi_lt_arg (f z)
    have h2 := Complex.arg_le_pi (f z)
    have h3 := Real.neg_pi_div_two_lt_arctan k
    have h4 := Real.arctan_lt_pi_div_two k
    rw [hval (Complex.slitPlane_ne_zero (hin hz)), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith
  obtain ⟨t, ht, h1⟩ := exists_im_lt (G := G) (x := x) (continuousOn_const.mul fun z hz =>
      (Complex.continuousAt_cpow_const_of_re_pos (hmem hz) (by norm_num)).comp_continuousWithinAt
        (h.continuousOn z hz))
    (.const_mul (fun z hz => (h.differentiableOn z hz).cpow_const (hin hz)) _) (hG0 hx) hre hr
  have him {z : ℂ} (hz : 0 < (f z).re) : (G z).im = Real.exp (Real.log ‖f z‖ / 4) *
      Real.sin ((Real.arctan ((f z).im / (f z).re) - Real.arctan k) / 4) ∧
      |Real.arctan ((f z).im / (f z).re) - Real.arctan k| < Real.pi := by
    refine ⟨?_, ?_⟩
    · rw [hval (harg hz).2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, (harg hz).1]
    · rw [abs_lt]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan k, Real.arctan_lt_pi_div_two k,
        Real.neg_pi_div_two_lt_arctan ((f z).im / (f z).re),
        Real.arctan_lt_pi_div_two ((f z).im / (f z).re)]
  refine h1.not_ge (le_trans (b := 0) ?_ ?_)
  · obtain h2 | ⟨h2, h3⟩ := (hr' ht).1
    · rw [hG0 h2, Complex.zero_im]
    · obtain ⟨h4, h5⟩ := him h2
      have h6 := Real.arctan_mono ((div_le_iff₀ h2).2 h3)
      rw [h4]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_) <;> linarith [(abs_lt.1 h5).1]
  · obtain h2 | ⟨h2, h3⟩ := (hr' ht).2
    · rw [hG0 h2, Complex.zero_im]
    · obtain ⟨h4, h5⟩ := him h2
      have h6 := Real.arctan_mono ((le_div_iff₀ h2).2 h3)
      rw [h4]
      refine mul_nonneg (Real.exp_pos _).le
        (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;> linarith [(abs_lt.1 h5).2]

end KnotContact
