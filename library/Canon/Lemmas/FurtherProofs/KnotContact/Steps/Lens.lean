/-
The holomorphic maps of the strip to a lens.
-/
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Lens.Strip
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Lens.Tanh

/-!
# Holomorphic functions on the strip

The region between a segment and an arc of a circle is the image of the strip under a hyperbolic
tangent, and this is the only holomorphic map of the strip that carries its edges to the real line
and to the prolonged arc, and its ends to the corners.

## Main results

* `KnotContact.lensMap_spec`, `KnotContact.exists_eq_lensMap`: the maps of the strip to the lens.
* `KnotContact.eq_zero_of_slope`: holomorphic functions with edges on two lines.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The map to the lens is holomorphic, and its edges are the segment and the arc. -/
theorem lensMap_spec {ϱ a : ℝ} (ha : 0 < a) (haϱ : a < ϱ) :
    (∃ U : Set ℂ, IsOpen U ∧ endStrip ⊆ U ∧ DifferentiableOn ℂ (lensMap ϱ a) U) ∧
      (∀ w ∈ endStrip, |(lensMap ϱ a w).re| < a ∧ 0 ≤ (lensMap ϱ a w).im ∧
        (lensMap ϱ a w).im ≤ arcHeight ϱ a (lensMap ϱ a w).re) ∧
      (∀ x : ℝ, (lensMap ϱ a x).im = 0) ∧
      (∀ x : ℝ, (lensMap ϱ a (x + Real.pi * Complex.I)).im =
        arcHeight ϱ a (lensMap ϱ a (x + Real.pi * Complex.I)).re) ∧
      (∀ w ∈ endStrip, deriv (lensMap ϱ a) w ≠ 0) ∧
      IsExpDecaying 1 (fun w => lensMap ϱ a w - a) ∧
      IsExpDecaying (-1) fun w => lensMap ϱ a w + a := by
  have hα := arcsin_mem_Ioo ha haϱ
  set α := Real.arcsin (a / ϱ) with hαd
  have hk : 0 < α / (2 * Real.pi) := div_pos hα.1 Real.two_pi_pos
  have hcosh (w : ℂ) (hw : w ∈ endStrip) : Complex.cosh ((α / (2 * Real.pi) : ℝ) * w) ≠ 0 := by
    have h := cosh_ne_zero_of_strip ha haϱ (w := w) (t := 0) (by linarith [hw.1, Real.pi_pos])
      (by linarith [hw.2])
    simpa using h
  have hd (w : ℂ) (hw : Complex.cosh ((α / (2 * Real.pi) : ℝ) * w) ≠ 0) :
      HasDerivAt (lensMap ϱ a) (a * ((Complex.cosh ((α / (2 * Real.pi) : ℝ) * w) ^ 2)⁻¹ *
        (α / (2 * Real.pi) : ℝ))) w := by
    have h := ((hasDerivAt_tanh hw).comp w
      ((hasDerivAt_id w).const_mul ((α / (2 * Real.pi) : ℝ) : ℂ))).const_mul (a : ℂ)
    rw [mul_one] at h
    exact h.congr_of_eventuallyEq (.of_forall fun v => lensMap_apply ϱ a v)
  refine ⟨⟨{w | Complex.cosh ((α / (2 * Real.pi) : ℝ) * w) ≠ 0}, ?_, hcosh, fun w hw =>
    (hd w hw).differentiableAt.differentiableWithinAt⟩, fun w hw => ?_, fun x => ?_, fun x => ?_,
    fun w hw => ?_, ?_, ?_⟩
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · obtain ⟨N, hN, h1, h2, h3⟩ := exists_lensMap_eq ha haϱ hw
    rw [← hαd] at h2 h3
    have hy0 : 0 ≤ α / Real.pi * w.im := mul_nonneg (div_nonneg hα.1.le Real.pi_pos.le) hw.1
    have hyα : α / Real.pi * w.im ≤ α := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left hw.2 hα.1.le
    have h4 : 0 ≤ (lensMap ϱ a w).im := by
      rw [h2]
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hα.2, Real.pi_pos]))
    refine ⟨h1, h4, le_sub_iff_add_le.2 (Real.le_sqrt_of_sq_le ?_)⟩
    have h5 : a * ϱ / N * Real.sin (α / Real.pi * w.im - α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by have := ha.trans haϱ; positivity)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hα.2, Real.pi_pos]))
    linarith
  · obtain ⟨N, hN, h1, h2, h3⟩ := exists_lensMap_eq ha haϱ (mem_endStrip_ofReal x)
    rw [h2]
    simp
  · have hw : (x + Real.pi * Complex.I : ℂ) ∈ endStrip := ⟨by simp [Real.pi_pos.le], by simp⟩
    obtain ⟨N, hN, h1, h2, h3⟩ := exists_lensMap_eq ha haϱ hw
    have h4 : α / Real.pi * (x + Real.pi * Complex.I : ℂ).im = α := by
      simp [Real.pi_ne_zero]
    rw [← hαd, h4] at h2 h3
    rw [sub_self, Real.sin_zero, mul_zero, add_zero] at h3
    have h5 : 0 ≤ (lensMap ϱ a (x + Real.pi * Complex.I)).im := by
      rw [h2]
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le (by linarith [hα.2, Real.pi_pos]))
    rw [arcHeight, ← eq_sub_of_add_eq h3, Real.sqrt_sq (by positivity), add_sub_cancel_right]
  · rw [(hd w (hcosh w hw)).deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') (mul_ne_zero
      (inv_ne_zero (pow_ne_zero 2 (hcosh w hw))) (Complex.ofReal_ne_zero.2 hk.ne'))
  · refine (isExpBelow_zero_iff.1 (isExpBelow_of_bound (fun n => ((isExpBound_one_sub_tanh hk
      (c := 0) (fun w hw => by rw [add_zero]; exact hcosh w hw) n).const_mul (-a)).congr
        fun w _ => ?_)
      (by linarith : -(2 * (α / (2 * Real.pi))) < 0))).2
    simp only [lensMap_apply, ← hαd, add_zero]
    ring
  · refine isExpDecaying_neg_one_of_flip (isExpBelow_of_bound (fun n => ((isExpBound_one_sub_tanh hk
      (fun w hw => cosh_ne_zero_of_strip ha haϱ (t := -Real.pi) (by linarith [hw.1])
        (by linarith [hw.2, Real.pi_pos])) n).const_mul a).congr fun w _ => ?_)
      (by linarith : -(2 * (α / (2 * Real.pi))) < 0))
    have h1 : ((α / (2 * Real.pi) : ℝ) : ℂ) * endFlip w =
        -((α / (2 * Real.pi) : ℝ) * w + (α / (2 * Real.pi) * -Real.pi : ℝ) * Complex.I) := by
      rw [endFlip]
      push_cast
      ring
    simp only [lensMap_apply, ← hαd, h1, Complex.tanh_neg]
    ring

section Unique

variable {ϱ a : ℝ} {f : ℂ → ℂ}

theorem differentiableAt_arcHeight {x : ℝ} (hx : |x| < ϱ) :
    DifferentiableAt ℝ (arcHeight ϱ a) x := by
  have h : ϱ ^ 2 - x ^ 2 ≠ 0 := (sub_pos.2 (sq_lt_sq' (neg_lt_of_abs_lt hx) (lt_of_abs_lt hx))).ne'
  exact ((differentiableAt_const (ϱ ^ 2)).sub (differentiableAt_id.pow 2)).sqrt h |>.sub_const _

/-- Where the real part of a map with edges on the real line and on the arc is largest or smallest
on an edge, the derivative along the edge vanishes. -/
theorem fderivWithin_one_eq_zero (hf : ContDiffOn ℝ ∞ f endStrip)
    (hre : ∀ w ∈ endStrip, |(f w).re| < ϱ) (h0 : ∀ x : ℝ, (f x).im = 0)
    (h1 : ∀ x : ℝ, (f (x + Real.pi * Complex.I)).im =
      arcHeight ϱ a (f (x + Real.pi * Complex.I)).re) {σ : ℝ} (hσ : σ ≠ 0) {w₀ : ℂ}
    (hw₀ : w₀ ∈ endStrip) (hi : w₀ ∉ interior endStrip)
    (hmax : ∀ w ∈ endStrip, σ * (f w).re ≤ σ * (f w₀).re) : fderivWithin ℝ f endStrip w₀ 1 = 0 := by
  have hw : w₀.re + w₀.im * Complex.I = w₀ := Complex.re_add_im w₀
  have hmem (s : ℝ) : s + w₀.im * Complex.I ∈ endStrip :=
    ⟨by simpa using hw₀.1, by simpa using hw₀.2⟩
  have hφ : HasDerivAt (fun s : ℝ => f (s + w₀.im * Complex.I)) (fderivWithin ℝ f endStrip w₀ 1)
      w₀.re := by
    have h2 : HasFDerivWithinAt f (fderivWithin ℝ f endStrip w₀) endStrip
        (w₀.re + w₀.im * Complex.I) :=
      hw.symm ▸ ((hf w₀ hw₀).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h3 : HasDerivAt (fun s : ℝ => s + w₀.im * Complex.I) 1 w₀.re :=
      Complex.ofRealCLM.hasDerivAt.add_const _
    exact (h2.comp_hasDerivWithinAt w₀.re h3.hasDerivWithinAt fun s _ => hmem s).hasDerivAt univ_mem
  set D := fderivWithin ℝ f endStrip w₀ 1
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w₀.re hφ
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w₀.re hφ
  have hD : D.re = 0 := by
    have h2 : IsLocalMax (fun s : ℝ => σ * (f (s + w₀.im * Complex.I)).re) w₀.re :=
      .of_forall fun s => by simpa only [hw] using hmax _ (hmem s)
    exact (mul_eq_zero.1 (h2.hasDerivAt_eq_zero (hr.const_mul σ))).resolve_left hσ
  refine Complex.ext hD ?_
  rw [interior_endStrip] at hi
  rcases hw₀.1.eq_or_lt with h2 | h2
  · refine him.unique ((hasDerivAt_const w₀.re (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => ?_))
    simpa [← h2] using h0 s
  · have h3 : w₀.im = Real.pi := hw₀.2.antisymm (not_lt.1 fun h4 => hi ⟨h2, h4⟩)
    have h4 := ((differentiableAt_arcHeight (a := a) (hre _ (hmem w₀.re))).hasDerivAt.comp w₀.re hr)
    have h5 := him.unique (h4.congr_of_eventuallyEq (.of_forall fun s => by simpa [h3] using h1 s))
    exact h5.trans (by rw [show Complex.reCLM D = 0 from hD, mul_zero]; rfl)

/-- Such a map stays between the two corners. -/
theorem mul_re_lt (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f endStrip)
    (hd : DifferentiableOn ℂ f (interior endStrip))
    (hre : ∀ w ∈ endStrip, |(f w).re| < ϱ) (h0 : ∀ x : ℝ, (f x).im = 0)
    (h1 : ∀ x : ℝ, (f (x + Real.pi * Complex.I)).im =
      arcHeight ϱ a (f (x + Real.pi * Complex.I)).re)
    (htop : Tendsto f (comap Complex.re atTop ⊓ 𝓟 endStrip) (𝓝 (a : ℂ)))
    (hbot : Tendsto f (comap Complex.re atBot ⊓ 𝓟 endStrip) (𝓝 (-a : ℂ))) {σ : ℝ} (hσ : |σ| = 1)
    {w : ℂ} (hw : w ∈ endStrip) : σ * (f w).re < a := by
  by_contra! hwa
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  obtain ⟨w₀, hw₀, hmax⟩ : ∃ w₀ ∈ endStrip, ∀ w ∈ endStrip, σ * (f w).re ≤ σ * (f w₀).re := by
    by_cases h : ∃ w ∈ endStrip, a < σ * (f w).re
    · obtain ⟨w₁, hw₁, h2⟩ := h
      have hc {b : ℂ} (hb : |b.re| = a) : ∀ᶠ z in 𝓝 b, σ * z.re < σ * (f w₁).re := by
        have h3 : |σ * b.re| = a := by rw [abs_mul, hσ, one_mul, hb]
        exact (continuous_const.mul Complex.continuous_re).continuousAt.eventually_lt_const
          ((le_abs_self (σ * b.re)).trans_lt (h3.trans_lt h2))
      obtain ⟨R, hR⟩ := exists_abs_re_le (htop.eventually (hc (by simp [ha.le])))
        (hbot.eventually (hc (by simp [ha.le])))
      have hw₁' : w₁ ∈ endStrip ∩ {w | |w.re| ≤ max R |w₁.re|} :=
        ⟨hw₁, le_max_right R |w₁.re|⟩
      obtain ⟨w₀, hw₀, h3⟩ := (isCompact_inter_strip _).exists_isMaxOn ⟨w₁, hw₁'⟩
        ((continuousOn_const (c := σ)).mul
          (Complex.continuous_re.comp_continuousOn hf.continuousOn) |>.mono inter_subset_left)
      refine ⟨w₀, hw₀.1, fun w hw => ?_⟩
      by_cases h4 : |w.re| ≤ max R |w₁.re|
      · exact h3 ⟨hw, h4⟩
      · exact (hR w hw ((le_max_left _ _).trans (not_le.1 h4).le)).le.trans
          (h3 hw₁')
    · push Not at h
      exact ⟨w, hw, fun w' hw' => (h w' hw').trans hwa⟩
  have hconst := eq_of_re_le (f := fun w => σ * f w) (contDiffOn_const.mul hf) (hd.const_mul _) hw₀
    (fun w hw => by simpa using hmax w hw) fun hi => by
      rw [fderivWithin_const_mul (uniqueDiffOn_endStrip w₀ hw₀)
        ((hf w₀ hw₀).differentiableWithinAt (by simp)), smul_apply,
        fderivWithin_one_eq_zero hf hre h0 h1 hσ0 hw₀ hi hmax, smul_zero]
  have h2 (x : ℝ) : f x = f w₀ := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hσ0)
    (hconst x (mem_endStrip_ofReal x))
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (h2 x).symm)
    (htop.comp (tendsto_ofReal_strip _))
  have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (h2 x).symm)
    (hbot.comp (tendsto_ofReal_strip _))
  have h5 := congrArg Complex.re (h3.symm.trans h4)
  rw [Complex.neg_re, Complex.ofReal_re] at h5
  linarith

/-- **The maps to the lens.** -/
theorem exists_eq_lensMap {ϱ a : ℝ} (ha : 0 < a) (haϱ : a < ϱ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f endStrip) (hd : DifferentiableOn ℂ f (interior endStrip))
    (hre : ∀ w ∈ endStrip, |(f w).re| < ϱ) (h0 : ∀ x : ℝ, (f x).im = 0)
    (h1 : ∀ x : ℝ, (f (x + Real.pi * Complex.I)).im =
      arcHeight ϱ a (f (x + Real.pi * Complex.I)).re)
    (htop : Tendsto f (comap Complex.re atTop ⊓ 𝓟 endStrip) (𝓝 (a : ℂ)))
    (hbot : Tendsto f (comap Complex.re atBot ⊓ 𝓟 endStrip) (𝓝 (-a : ℂ))) :
    ∃ t : ℝ, ∀ w ∈ endStrip, f w = lensMap ϱ a (w + t) := by
  have hlt (w : ℂ) (hw : w ∈ endStrip) : |(f w).re| < a := by
    have h2 := mul_re_lt ha hf hd hre h0 h1 htop hbot (σ := 1) (by simp) hw
    have h3 := mul_re_lt ha hf hd hre h0 h1 htop hbot (σ := -1) (by simp) hw
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hp (w : ℂ) (hw : w ∈ endStrip) : 0 < (a + f w).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [neg_lt_of_abs_lt (hlt w hw)]
  have hm (w : ℂ) (hw : w ∈ endStrip) : 0 < (a - f w).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [lt_of_abs_lt (hlt w hw)]
  have hα := arcsin_mem_Ioo ha haϱ
  set α := Real.arcsin (a / ϱ) with hαd
  have him (w : ℂ) : (Complex.log (a + f w) - Complex.log (a - f w) - (α / Real.pi : ℝ) * w).im =
      (a + f w).arg - (a - f w).arg - α / Real.pi * w.im := by
    rw [Complex.sub_im, Complex.sub_im, Complex.log_im, Complex.log_im, Complex.im_ofReal_mul]
  obtain ⟨c, hc⟩ := exists_eq_ofReal (C := 3 * Real.pi) (R := 0)
    (F := fun w => Complex.log (a + f w) - Complex.log (a - f w) - (α / Real.pi : ℝ) * w)
    (diffContOnCl_of_strip
      ((((continuousOn_const.add hf.continuousOn).clog fun w hw => .inl (hp w hw)).sub
        ((continuousOn_const.sub hf.continuousOn).clog fun w hw => .inl (hm w hw))).sub
        (by fun_prop))
      ((((hd.const_add _).clog fun w hw => .inl (hp w (interior_subset hw))).sub
        ((hd.const_sub _).clog fun w hw => .inl (hm w (interior_subset hw)))).sub (by fun_prop)))
    (fun w hw => by
      have hs : w ∈ endStrip := ⟨hw.ge, hw.trans_le Real.pi_pos.le⟩
      have h2 : f w = ((f w).re : ℂ) := Complex.ext rfl (by
        rw [show w = (w.re : ℂ) from Complex.ext rfl hw]
        exact h0 w.re)
      have h3 := hp w hs
      have h4 := hm w hs
      rw [h2, ← Complex.ofReal_add, Complex.ofReal_re] at h3
      rw [h2, ← Complex.ofReal_sub, Complex.ofReal_re] at h4
      rw [him, hw, h2, ← Complex.ofReal_add, ← Complex.ofReal_sub,
        Complex.arg_ofReal_of_nonneg h3.le, Complex.arg_ofReal_of_nonneg h4.le, mul_zero,
        sub_self, sub_zero])
    (fun w hw => by
      have hs : w ∈ endStrip := ⟨hw ▸ Real.pi_pos.le, hw.le⟩
      have h2 : w = w.re + Real.pi * Complex.I := Complex.ext (by simp) (by simp [hw])
      have h3 := arg_sub_arg_of_arc ha haϱ (hlt w hs) (by rw [h2]; exact h1 w.re)
      rw [him, h3, hw, div_mul_cancel₀ _ Real.pi_ne_zero, sub_self])
    fun w hw _ => by
      have h2 := Complex.abs_arg_le_pi (a + f w)
      have h3 := Complex.abs_arg_le_pi (a - f w)
      have h4 : |α / Real.pi * w.im| ≤ Real.pi := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg hα.1.le Real.pi_pos.le) hw.1), div_mul_eq_mul_div,
          div_le_iff₀ Real.pi_pos]
        exact mul_le_mul (by linarith [hα.2, Real.pi_pos]) hw.2 hw.1 Real.pi_pos.le
      rw [him]
      exact (abs_sub _ _).trans (by linarith [abs_sub (a + f w).arg (a - f w).arg])
  refine ⟨c * Real.pi / α, fun w hw => ?_⟩
  have h2 := hc w hw
  set v : ℂ := (α / (2 * Real.pi) : ℝ) * (w + (c * Real.pi / α : ℝ)) with hv
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.1.ne'
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hne (z : ℂ) (hz : 0 < z.re) : z ≠ 0 := fun h => by simp [h] at hz
  have h3 : Complex.log (a + f w) = v + v + Complex.log (a - f w) := by
    have h4 : v + v = c + (α / Real.pi : ℝ) * w := by
      rw [hv]
      push_cast
      field_simp
      ring
    rw [h4, ← h2]
    ring
  have h4 : (a + f w) * Complex.exp (-v) = Complex.exp v * (a - f w) := by
    have h5 := congrArg Complex.exp h3
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (hne _ (hp w hw)),
      Complex.exp_log (hne _ (hm w hw))] at h5
    rw [h5, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero v]
  have h5 : f w * Complex.cosh v = a * Complex.sinh v := by
    rw [Complex.cosh, Complex.sinh]
    linear_combination h4 / 2
  have h6 : Complex.cosh v ≠ 0 := fun h => by
    rw [Complex.cosh, div_eq_zero_iff, or_iff_left two_ne_zero] at h
    have h7 : 2 * a * Complex.exp v = 0 := by linear_combination (a + f w) * h - h4
    simp [ha.ne', Complex.exp_ne_zero] at h7
  rw [lensMap_apply, ← hαd, ← hv, Complex.tanh_eq_sinh_div_cosh, mul_div_assoc', ← h5,
    mul_div_cancel_right₀ _ h6]

end Unique

/-- A holomorphic function on the strip that is real on one edge and on a line of slope `±1` on the
other, and tends to zero at both ends, is zero. -/
theorem eq_zero_of_slope {f : ℂ → ℂ} {ε : ℝ} (hε : |ε| = 1) (hf : ContinuousOn f endStrip)
    (hd : DifferentiableOn ℂ f (interior endStrip)) (h0 : ∀ x : ℝ, (f x).im = 0)
    (h1 : ∀ x : ℝ, (f (x + Real.pi * Complex.I)).im = ε * (f (x + Real.pi * Complex.I)).re)
    (htop : Tendsto f (comap Complex.re atTop ⊓ 𝓟 endStrip) (𝓝 0))
    (hbot : Tendsto f (comap Complex.re atBot ⊓ 𝓟 endStrip) (𝓝 0)) : ∀ w ∈ endStrip, f w = 0 := by
  have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
  have him (z : ℂ) : (z ^ 4).im = 4 * z.re * z.im * (z.re ^ 2 - z.im ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
    ring
  obtain ⟨R, hR⟩ := exists_abs_re_le (htop.eventually (ball_mem_nhds 0 one_pos))
    (hbot.eventually (ball_mem_nhds 0 one_pos))
  obtain ⟨c, hc⟩ := exists_eq_ofReal (F := fun w => f w ^ 4) (C := 1) (R := R)
    (diffContOnCl_of_strip (hf.pow 4) (hd.pow 4))
    (fun w hw => by
      rw [him, show w = (w.re : ℂ) from Complex.ext rfl hw, h0, mul_zero, zero_mul])
    (fun w hw => by
      rw [him, show w = w.re + Real.pi * Complex.I by simp [← hw], h1, mul_pow, hε2, one_mul,
        sub_self, mul_zero])
    fun w hw hr => by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by simpa using (hR w hw hr).le)
  have h2 : (0 : ℂ) ^ 4 = c := tendsto_nhds_unique ((htop.comp (tendsto_ofReal_strip _)).pow 4)
    (tendsto_const_nhds.congr fun x => (hc x (mem_endStrip_ofReal x)).symm)
  exact fun w hw => eq_zero_of_pow_eq_zero ((hc w hw).trans (h2.symm.trans (zero_pow four_ne_zero)))

end KnotContact
