/-
The hyperbolic tangent on the strip.
-/
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The hyperbolic tangent on the strip

The map `lensMap` in real coordinates, the angle under which the segment is seen from the points of
the arc, and the decay of the hyperbolic tangent at the end of the strip.
-/

open Set
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

variable {ϱ a : ℝ}

theorem arcsin_mem_Ioo (ha : 0 < a) (haϱ : a < ϱ) : Real.arcsin (a / ϱ) ∈ Ioo 0 (Real.pi / 2) :=
  ⟨Real.arcsin_pos.2 (div_pos ha (ha.trans haϱ)),
    Real.arcsin_lt_pi_div_two.2 ((div_lt_one (ha.trans haϱ)).2 haϱ)⟩

theorem mul_sin_arcsin (ha : 0 < a) (haϱ : a < ϱ) : ϱ * Real.sin (Real.arcsin (a / ϱ)) = a := by
  have h := ha.trans haϱ
  rw [Real.sin_arcsin (by linarith [div_pos ha h]) ((div_lt_one h).2 haϱ).le,
    mul_div_cancel₀ _ h.ne']

theorem mul_cos_arcsin (ha : 0 < a) (haϱ : a < ϱ) :
    ϱ * Real.cos (Real.arcsin (a / ϱ)) = √(ϱ ^ 2 - a ^ 2) := by
  have h := ha.trans haϱ
  rw [Real.cos_arcsin, ← Real.sqrt_sq h.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  congr 1
  field_simp

/-- The segment is seen from the points of the arc under one angle. -/
theorem arg_sub_arg_of_arc (ha : 0 < a) (haϱ : a < ϱ) {z : ℂ} (hz : |z.re| < a)
    (h : z.im = arcHeight ϱ a z.re) :
    (a + z).arg - (a - z).arg = Real.arcsin (a / ϱ) := by
  have h1 : 0 < (a + z).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [neg_lt_of_abs_lt hz]
  have h2 : 0 < (a - z).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [lt_of_abs_lt hz]
  have h3 : |(a + z).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h1)
  have h4 : |(a - z).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h2)
  rw [abs_lt] at h3 h4
  have h5 : (conj (a - z)).arg = -(a - z).arg := by
    rw [Complex.arg_conj, if_neg (by linarith [Real.pi_pos])]
  have hne (w : ℂ) (hw : 0 < w.re) : w ≠ 0 := fun h => by simp [h] at hw
  have hα := arcsin_mem_Ioo ha haϱ
  have hsq : z.re ^ 2 < a ^ 2 := sq_lt_sq' (neg_lt_of_abs_lt hz) (lt_of_abs_lt hz)
  have hϱ : a ^ 2 < ϱ ^ 2 := pow_lt_pow_left₀ haϱ ha.le two_ne_zero
  have h6 : (a + z) * conj (a - z) = (2 * ϱ * z.im : ℝ) *
      (Complex.cos (Real.arcsin (a / ϱ)) + Complex.sin (Real.arcsin (a / ϱ)) * Complex.I) := by
    have e1 := Real.sq_sqrt (sub_nonneg.2 (hsq.trans hϱ).le)
    have e2 := Real.sq_sqrt (sub_nonneg.2 hϱ.le)
    rw [← mul_cos_arcsin ha haϱ] at e2
    have e3 : √(ϱ ^ 2 - z.re ^ 2) = z.im + ϱ * Real.cos (Real.arcsin (a / ϱ)) := by
      rw [h, arcHeight, ← mul_cos_arcsin ha haϱ, sub_add_cancel]
    rw [e3] at e1
    have e4 := mul_sin_arcsin ha haϱ
    refine Complex.ext ?_ ?_
    · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      linear_combination e2 - e1
    · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      linear_combination (-2 * z.im) * e4
  have h7 : 0 < z.im := by
    rw [h, arcHeight, sub_pos]
    exact Real.sqrt_lt_sqrt (sub_nonneg.2 hϱ.le) (by linarith)
  rw [sub_eq_add_neg, ← h5, ← Complex.arg_mul (hne _ h1) (hne _ (by simpa using h2))
    (by rw [h5]; constructor <;> linarith), h6, Complex.arg_mul_cos_add_sin_mul_I
      (by have := ha.trans haϱ; positivity) ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩]

theorem cosh_ne_zero_of_cos {z : ℂ} (h : Real.cos z.im ≠ 0) : Complex.cosh z ≠ 0 := fun h0 => by
  rw [← Complex.re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I] at h0
  have h1 := congrArg Complex.re h0
  simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at h1
  exact h1.elim (Real.cosh_pos _).ne' h

/-- The real and imaginary parts of the hyperbolic tangent. -/
theorem tanh_add_mul_I (x y : ℝ) (h : Real.cos y ≠ 0) : Complex.tanh (x + y * Complex.I) =
    (Real.sinh x * Real.cosh x / (Real.sinh x ^ 2 + Real.cos y ^ 2) : ℝ) +
      (Real.sin y * Real.cos y / (Real.sinh x ^ 2 + Real.cos y ^ 2) : ℝ) * Complex.I := by
  have hN : 0 < Real.sinh x ^ 2 + Real.cos y ^ 2 := by positivity
  have hN' : (Complex.sinh x ^ 2 + Complex.cos y ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast hN.ne'
  have hC : Complex.cosh (x + y * Complex.I) ≠ 0 := cosh_ne_zero_of_cos (by simpa using h)
  rw [Complex.tanh_eq_sinh_div_cosh, div_eq_iff hC]
  rw [Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  field_simp
  linear_combination Complex.sinh x * Complex.cos y * (Complex.sin_sq_add_cos_sq (y : ℂ) -
    Complex.cosh_sq (x : ℂ) - Complex.sin y ^ 2 * Complex.I_sq)

/-- The map to the lens in real terms. -/
theorem exists_lensMap_eq (ha : 0 < a) (haϱ : a < ϱ) {w : ℂ} (hw : w ∈ endStrip) :
    ∃ N > 0, |(lensMap ϱ a w).re| < a ∧
      (lensMap ϱ a w).im = a / (2 * N) * Real.sin (Real.arcsin (a / ϱ) / Real.pi * w.im) ∧
      ((lensMap ϱ a w).im + √(ϱ ^ 2 - a ^ 2)) ^ 2 + (lensMap ϱ a w).re ^ 2 = ϱ ^ 2 +
        a * ϱ / N * Real.sin (Real.arcsin (a / ϱ) / Real.pi * w.im - Real.arcsin (a / ϱ)) := by
  set α := Real.arcsin (a / ϱ) with hα
  set x := α / (2 * Real.pi) * w.re with hx
  set y := α / (2 * Real.pi) * w.im with hy
  have hα' := arcsin_mem_Ioo ha haϱ
  have h2y : α / Real.pi * w.im = 2 * y := by
    rw [hy]
    field_simp
  have hy0 : 0 ≤ y := mul_nonneg (div_nonneg hα'.1.le (by positivity)) hw.1
  have hyα : 2 * y ≤ α := by
    rw [← h2y, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hw.2 hα'.1.le
  have hc : 0 < Real.cos (2 * y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hα'.2]⟩
  have hc' : Real.cos y ≠ 0 := fun h => by
    rw [Real.cos_two_mul, h] at hc
    norm_num at hc
  have hL : lensMap ϱ a w = a * Complex.tanh (x + y * Complex.I) := by
    rw [lensMap]
    congr 2
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast [hx, hy]
    ring
  rw [tanh_add_mul_I x y hc'] at hL
  set N := Real.sinh x ^ 2 + Real.cos y ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hre : (lensMap ϱ a w).re = a * (Real.sinh x * Real.cosh x / N) := by
    simp only [hL, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      add_zero]
  have him : (lensMap ϱ a w).im = a * (Real.sin y * Real.cos y / N) := by
    simp only [hL, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.I_im, mul_one,
      zero_add]
  refine ⟨N, hN0, ?_, ?_, ?_⟩
  · rw [hre, abs_mul, abs_of_pos ha]
    refine mul_lt_of_lt_one_right ha ?_
    rw [abs_div, abs_of_pos hN0, div_lt_one hN0]
    refine abs_lt_of_sq_lt_sq ?_ hN0.le
    rw [Real.cos_two_mul] at hc
    rw [mul_pow, Real.cosh_sq, hN]
    nlinarith [sq_nonneg (Real.sinh x), sq_nonneg (Real.cos y)]
  · rw [him, h2y, Real.sin_two_mul]
    field_simp
  · have e1 : (Real.sin y * Real.cos y) ^ 2 + (Real.sinh x * Real.cosh x) ^ 2 =
        N * (N + 1 - 2 * Real.cos y ^ 2) := by
      rw [hN, mul_pow, mul_pow, Real.cosh_sq, Real.sin_sq]
      ring
    have e2 := mul_sin_arcsin ha haϱ
    have e3 := Real.sin_sq_add_cos_sq α
    rw [hre, him, h2y, ← mul_cos_arcsin ha haϱ, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
    rw [← hα] at e2 ⊢
    field_simp
    linear_combination a ^ 2 * e1 + N ^ 2 * ϱ ^ 2 * e3 +
      (-N ^ 2 * (ϱ * Real.sin α + a) + N * a * (2 * Real.cos y ^ 2 - 1)) * e2

theorem hasDerivAt_tanh {z : ℂ} (h : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh ((Complex.cosh z ^ 2)⁻¹) z := by
  have h1 := (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) h
  rw [← sq, ← sq, Complex.cosh_sq, add_sub_cancel_left, ← Complex.cosh_sq, one_div] at h1
  exact h1.congr_of_eventuallyEq (.of_forall Complex.tanh_eq_sinh_div_cosh)

/-- The hyperbolic tangent tends to one, with all derivatives. -/
theorem isExpBound_one_sub_tanh {k : ℝ} (hk : 0 < k) {c : ℂ}
    (hc : ∀ w ∈ endStrip, Complex.cosh (k * w + c) ≠ 0) (n : ℕ) :
    IsExpBound n (-(2 * k)) fun w => 1 - Complex.tanh (k * w + c) := by
  have hd (w : ℂ) (hw : w ∈ endStrip) : HasDerivAt (fun w => 1 - Complex.tanh (k * w + c))
      (-k * ((1 - Complex.tanh (k * w + c)) * (2 + -1 * (1 - Complex.tanh (k * w + c))))) w := by
    have h1 := ((hasDerivAt_tanh (hc w hw)).comp w
      (((hasDerivAt_id w).const_mul (k : ℂ)).add_const c)).const_sub 1
    refine h1.congr_deriv ?_
    have h2 : (Complex.cosh (k * w + c) ^ 2)⁻¹ = 1 - Complex.tanh (k * w + c) ^ 2 := by
      have := hc w hw
      rw [Complex.tanh_eq_sinh_div_cosh]
      field_simp
      rw [Complex.cosh_sq]
      ring
    rw [h2]
    ring
  have h0 : IsExpBound 0 (-(2 * k)) fun w => 1 - Complex.tanh (k * w + c) := by
    refine isExpBound_zero_of_le (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
      (C := 4 * Real.exp (-(2 * c.re))) (R := (1 - c.re) / k) fun w hw hr => ?_
    have hre : (k * w + c).re = k * w.re + c.re := by simp
    have hx : 1 ≤ (k * w + c).re := by
      rw [hre]
      linarith [(div_le_iff₀' hk).1 hr]
    have h1 : 1 - Complex.tanh (k * w + c) =
        Complex.exp (-(k * w + c)) / Complex.cosh (k * w + c) := by
      rw [eq_div_iff (hc w hw), Complex.tanh_eq_sinh_div_cosh, sub_mul, one_mul,
        div_mul_cancel₀ _ (hc w hw), Complex.cosh_sub_sinh]
    set u := k * w + c
    have h2 : Real.exp u.re / 4 ≤ ‖Complex.cosh u‖ := by
      have h3 := norm_sub_le_norm_add (Complex.exp u) (Complex.exp (-u))
      rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h3
      have h4 : Real.exp (-u.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 := Real.add_one_le_exp u.re
      rw [Complex.cosh, norm_div, Complex.norm_ofNat]
      linarith
    rw [h1, norm_div, Complex.norm_exp, Complex.neg_re, div_le_iff₀ (norm_pos_iff.2 (hc w hw))]
    have h3 : Real.exp (-u.re) = 4 * Real.exp (-(2 * c.re)) * Real.exp (-(2 * k) * w.re) *
        (Real.exp u.re / 4) := by
      have e1 : -u.re = -(2 * c.re) + -(2 * k) * w.re + u.re := by
        rw [hre]
        ring
      conv_lhs => rw [e1, Real.exp_add, Real.exp_add]
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hA : IsExpBound n (-(2 * k)) fun w => -k * ((1 - Complex.tanh (k * w + c)) *
        (2 + -1 * (1 - Complex.tanh (k * w + c)))) := by
      simpa using (ih.mul ((isExpBound_const n 2).add
        ((ih.mono le_rfl (by linarith : -(2 * k) ≤ 0)).const_mul (-1)))).const_mul (-k)
    refine h0.succ_of_partials (fun w hw => ?_) hA (hA.const_mul Complex.I)
    refine ((hd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp only [derivMap_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im v]
    ring

theorem lensMap_apply (ϱ a : ℝ) (w : ℂ) : lensMap ϱ a w =
    a * Complex.tanh ((Real.arcsin (a / ϱ) / (2 * Real.pi) : ℝ) * w) := by
  rw [lensMap]
  push_cast
  rfl

theorem cosh_ne_zero_of_strip (ha : 0 < a) (haϱ : a < ϱ) {w : ℂ} {t : ℝ} (h1 : -Real.pi ≤ w.im + t)
    (h2 : w.im + t ≤ Real.pi) :
    Complex.cosh ((Real.arcsin (a / ϱ) / (2 * Real.pi) : ℝ) * w +
      (Real.arcsin (a / ϱ) / (2 * Real.pi) * t : ℝ) * Complex.I) ≠ 0 := by
  have hα := arcsin_mem_Ioo ha haϱ
  set α := Real.arcsin (a / ϱ)
  refine cosh_ne_zero_of_cos (ne_of_gt (Real.cos_pos_of_mem_Ioo ?_))
  have h3 : ((α / (2 * Real.pi) : ℝ) * w + (α / (2 * Real.pi) * t : ℝ) * Complex.I).im =
      α / (2 * Real.pi) * (w.im + t) := by
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im]
    ring
  have h4 : |α / (2 * Real.pi) * (w.im + t)| ≤ α / 2 := by
    rw [abs_mul, abs_of_pos (div_pos hα.1 Real.two_pi_pos)]
    refine (mul_le_mul_of_nonneg_left (abs_le.2 ⟨h1, h2⟩)
      (div_pos hα.1 Real.two_pi_pos).le).trans_eq ?_
    field_simp
  rw [h3]
  exact abs_lt.1 (h4.trans_lt (by linarith [hα.1, hα.2]))

end KnotContact
