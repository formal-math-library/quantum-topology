/-
The logarithm of the sine, its integral, and the phase function of a quantum 6j-symbol.
-/
import Canon.Lemmas.Links.SixJ.LogSine
import Canon.Published.SixJ.PhaseFunction
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The derivative of the phase function of a quantum `6j`-symbol

`Published.SixJ.logSine` is a holomorphic branch of `log sin (π u)`, and the principal one if the
real part of `u` is between `0` and `1`. The log-sine integral is an antiderivative.

* `Published.SixJ.exp_logSine`
* `Published.SixJ.logSine_eq_log_sin`
* `Published.SixJ.hasDerivAt_logSine`
* `Published.SixJ.hasDerivAt_logSineIntegral_of_im_ne_zero`
* `Published.SixJ.hasDerivAt_logSineIntegral`
* `Published.SixJ.logSineIntegral_ofReal`
* `Published.SixJ.hasDerivAt_phaseFunction`
-/

open Set Complex Topology

open scoped Real

namespace Published.SixJ

/-! ### The logarithm of the sine -/

/-- The real part of the sine of a complex number. -/
theorem re_sin (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  have h : sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [sin_eq]
    push_cast
    rfl
  rw [h, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]

/-- If the real part of `v` is between `0` and `1`, the sine of `π v` has positive real part. -/
theorem re_sin_pos {v : ℂ} (h0 : 0 < v.re) (h1 : v.re < 1) : 0 < (sin (π * v)).re := by
  rw [re_sin, re_ofReal_mul]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
    (Real.cosh_pos _)

/-- The function is a logarithm of the sine. -/
theorem exp_logSine {u : ℂ} (hu : sin (π * u) ≠ 0) : exp (logSine u) = sin (π * u) := by
  have hi : (if 0 ≤ u.im then I else -I) = I ∨ (if 0 ≤ u.im then I else -I) = -I := by
    split_ifs <;> simp
  have h := two_mul_sin_pi_mul hi u
  have h' : 1 - exp (2 * π * (if 0 ≤ u.im then I else -I) * u) ≠ 0 := fun h' => by
    rw [h', zero_mul] at h
    exact hu ((mul_eq_zero.1 h).resolve_left two_ne_zero)
  rw [logSine, exp_sub, sub_eq_add_neg, exp_add, exp_log h', ← h, ← ofReal_exp,
    Real.exp_log two_pos, ofReal_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-- The absolute value of the exponential in the formula. -/
theorem norm_exp_two_pi_mul (u : ℂ) :
    ‖exp (2 * π * (if 0 ≤ u.im then I else -I) * u)‖ = Real.exp (-(2 * π * |u.im|)) := by
  rw [norm_exp]
  congr 1
  split_ifs with h
  · rw [abs_of_nonneg h]
    simp
  · rw [abs_of_neg (not_le.1 h)]
    simp

/-- A bound for the argument of the sine. -/
theorem abs_im_logSine_le (u : ℂ) : |(logSine u).im| ≤ π / 2 + π * |u.re - 1 / 2| := by
  have h : |(π * (if 0 ≤ u.im then I else -I) * (u - 1 / 2)).im| = π * |u.re - 1 / 2| := by
    split_ifs <;> simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [logSine, sub_im, ofReal_im, sub_zero, sub_im, log_im, ← h]
  refine (abs_sub _ _).trans (add_le_add_left (abs_arg_le_pi_div_two_iff.2 ?_) _)
  rw [sub_re, one_re, sub_nonneg]
  refine (re_le_norm _).trans ?_
  rw [norm_exp_two_pi_mul, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- If the real part of `u` is between `0` and `1`, the value is the principal one. -/
theorem logSine_eq_log_sin {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) :
    logSine u = log (sin (π * u)) := by
  have h := abs_im_logSine_le u
  have h' : |u.re - 1 / 2| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have h'' : |(logSine u).im| < π := by nlinarith [Real.pi_pos]
  rw [abs_lt] at h''
  have hsin : sin (π * u) ≠ 0 := fun h => by
    have := re_sin_pos h0 h1
    rw [h] at this
    exact lt_irrefl _ this
  rw [← exp_logSine hsin, log_exp h''.1 h''.2.le]

/-- The function is measurable. -/
theorem measurable_logSine : Measurable logSine := by
  have h : Measurable fun u : ℂ => if 0 ≤ u.im then I else -I :=
    Measurable.ite (measurableSet_le measurable_const measurable_im) measurable_const
      measurable_const
  unfold logSine
  fun_prop

/-- The sine is at least as large as the imaginary part of its argument. -/
theorem abs_im_le_norm_sin (z : ℂ) : |z.im| ≤ ‖sin z‖ := by
  have h₁ : ‖exp (-z * I)‖ = Real.exp z.im := by simp [norm_exp]
  have h₂ : ‖exp (z * I)‖ = Real.exp (-z.im) := by simp [norm_exp]
  calc |z.im| ≤ |Real.sinh z.im| := by
        rw [Real.abs_sinh]
        exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    _ = |‖exp (-z * I)‖ - ‖exp (z * I)‖| / 2 := by
        rw [h₁, h₂, Real.sinh_eq, abs_div, abs_two]
    _ ≤ ‖exp (-z * I) - exp (z * I)‖ / 2 :=
        div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) two_pos.le
    _ = ‖sin z‖ := by rw [sin, norm_div, norm_mul, norm_I, mul_one, RCLike.norm_ofNat]

/-- The sine of `π u` has no zeros outside the real line. -/
theorem sin_pi_mul_ne_zero {u : ℂ} (hu : u.im ≠ 0) : sin (π * u) ≠ 0 := by
  intro h
  have := abs_im_le_norm_sin (π * u)
  rw [h, norm_zero, im_ofReal_mul, abs_nonpos_iff] at this
  exact mul_ne_zero Real.pi_ne_zero hu this

/-- The derivative of the logarithm of the sine outside the real line. -/
theorem hasDerivAt_logSine {u : ℂ} (hu : u.im ≠ 0) :
    HasDerivAt logSine (π * cos (π * u) / sin (π * u)) u := by
  have h₀ : ∀ᶠ z : ℂ in 𝓝 u, z.im ≠ 0 ∧ (0 ≤ z.im ↔ 0 ≤ u.im) := by
    rcases hu.lt_or_gt with h | h
    · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with z hz
      exact ⟨ne_of_lt hz, iff_of_false (not_le.2 hz) (not_le.2 h)⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with z hz
      exact ⟨ne_of_gt hz, iff_of_true (le_of_lt hz) h.le⟩
  have h₁ : 1 - exp (2 * π * (if 0 ≤ u.im then I else -I) * u) ∈ slitPlane := by
    rw [sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_exp_two_pi_mul, Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  have h₂ : DifferentiableAt ℂ logSine u := by
    have : DifferentiableAt ℂ (fun z => log (1 - exp (2 * π * (if 0 ≤ u.im then I else -I) * z)) -
        π * (if 0 ≤ u.im then I else -I) * (z - 1 / 2) - Real.log 2) u := by
      fun_prop (disch := exact h₁)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h₀] with z hz
    simp only [logSine, hz.2]
  have h₃ := h₂.hasDerivAt.cexp
  have h₄ : HasDerivAt (fun z : ℂ => sin (π * z)) (cos (π * u) * π) u := by
    simpa using ((hasDerivAt_id u).const_mul (π : ℂ)).csin
  have h₅ := h₃.unique (h₄.congr_of_eventuallyEq (h₀.mono fun z hz =>
    exp_logSine (sin_pi_mul_ne_zero hz.1)))
  rw [exp_logSine (sin_pi_mul_ne_zero hu)] at h₅
  rw [mul_comm, ← h₅, mul_div_cancel_left₀ _ (sin_pi_mul_ne_zero hu)]
  exact h₂.hasDerivAt

/-- The derivative of the logarithm of the sine, if the real part is between `0` and `1`. -/
theorem hasDerivAt_logSine_of_re {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) :
    HasDerivAt logSine (π * cos (π * u) / sin (π * u)) u := by
  have h₁ : HasDerivAt (fun z : ℂ => log (sin (π * z))) (cos (π * u) * π / sin (π * u)) u := by
    simpa using ((hasDerivAt_id u).const_mul (π : ℂ)).csin.clog (Or.inl (re_sin_pos h0 h1))
  rw [mul_comm (π : ℂ)]
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨h0, h1⟩] with z hz
  exact logSine_eq_log_sin hz.1 hz.2

/-! ### The log-sine integral -/

/-- A lower bound for the sine along the segment from `0` to `v`, if the real part of `v` is between
`0` and `1`. -/
theorem mul_sin_le_norm_sin {v : ℂ} (h0 : 0 < v.re) (h1 : v.re < 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : t * Real.sin (π * v.re) ≤ ‖sin (π * (t * v))‖ := by
  have hs : t * Real.sin (π * v.re) ≤ Real.sin (π * (t * v.re)) := by
    have := (strictConcaveOn_sin_Icc.concaveOn).2 (x := 0) ⟨le_rfl, Real.pi_nonneg⟩
      (y := π * v.re) ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (sub_nonneg.2 ht.2) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add] at this
    rwa [show π * (t * v.re) = t * (π * v.re) by ring]
  have hs0 : 0 ≤ t * Real.sin (π * v.re) :=
    mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
  have h : (sin (π * (t * v))).re =
      Real.sin (π * (t * v.re)) * Real.cosh (π * (t * v.im)) := by
    rw [re_sin, re_ofReal_mul, re_ofReal_mul, im_ofReal_mul, im_ofReal_mul]
  refine (hs.trans (le_mul_of_one_le_right (hs0.trans hs)
    (Real.one_le_cosh (π * (t * v.im))))).trans ?_
  rw [← h]
  exact re_le_norm _

/-- Outside the real line the log-sine integral is an antiderivative of the logarithm of the
sine. -/
theorem hasDerivAt_logSineIntegral_of_im_ne_zero {v : ℂ} (hv : v.im ≠ 0) :
    HasDerivAt logSineIntegral (logSine v) v := by
  have hv' : 0 < |v.im| := abs_pos.2 hv
  let s : Set ℂ := {u | |v.im| / 2 < |u.im| ∧ ‖u‖ < ‖v‖ + 1}
  have hs : s ∈ 𝓝 v := ((isOpen_lt continuous_const continuous_im.abs).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨half_lt_self hv', lt_add_one ‖v‖⟩
  have him (u : ℂ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ((t : ℂ) * u).im ≠ 0 := by
    rw [im_ofReal_mul]
    exact mul_ne_zero ht.1.ne' (abs_pos.1 ((half_pos hv').trans hu.1))
  refine hasDerivAt_mul_integral measurable_logSine hs (m := π * (|v.im| / 2)) (M := ‖v‖ + 1)
    (K := π / 2 + π * (‖v‖ + 1 + 1 / 2)) (by positivity) (fun u hu => hu.2.le) (fun u hu t ht => ?_)
    (fun u hu t ht => exp_logSine (sin_pi_mul_ne_zero (him u hu t ht))) (fun u hu t ht => ?_)
    (fun u hu t ht => hasDerivAt_logSine (him u hu t ht))
  · refine le_trans ?_ (abs_im_le_norm_sin _)
    rw [im_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht.1,
      mul_left_comm]
    have := ht.1
    gcongr
    exact hu.1.le
  · refine (abs_im_logSine_le _).trans ?_
    gcongr
    rw [re_ofReal_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ((abs_re_le_norm u).trans hu.2.le)

/-- If the real part of `v` is between `0` and `1`, the log-sine integral has the principal value of
`log sin (π v)` as its derivative. -/
theorem hasDerivAt_logSineIntegral {v : ℂ} (h0 : 0 < v.re) (h1 : v.re < 1) :
    HasDerivAt logSineIntegral (log (sin (π * v))) v := by
  have hsin : 0 < Real.sin (π * v.re) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  let s : Set ℂ :=
    {u | (0 < u.re ∧ u.re < 1) ∧ Real.sin (π * v.re) / 2 < Real.sin (π * u.re) ∧ ‖u‖ < ‖v‖ + 1}
  have hs : s ∈ 𝓝 v := ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_re.const_mul π))).inter
        (isOpen_lt continuous_norm continuous_const)) |>.mem_nhds
          ⟨⟨h0, h1⟩, half_lt_self hsin, lt_add_one ‖v‖⟩
  have hre (u : ℂ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      0 < ((t : ℂ) * u).re ∧ ((t : ℂ) * u).re < 1 := by
    rw [re_ofReal_mul]
    exact ⟨mul_pos ht.1 hu.1.1, (mul_le_of_le_one_left hu.1.1.le ht.2).trans_lt hu.1.2⟩
  rw [← logSine_eq_log_sin h0 h1]
  refine hasDerivAt_mul_integral measurable_logSine hs (m := Real.sin (π * v.re) / 2)
    (M := ‖v‖ + 1) (K := π / 2 + π * 1) (by positivity) (fun u hu => hu.2.2.le)
    (fun u hu t ht => ?_) (fun u hu t ht => exp_logSine fun h => ?_) (fun u hu t ht => ?_)
    (fun u hu t ht => hasDerivAt_logSine_of_re (hre u hu t ht).1 (hre u hu t ht).2)
  · exact (mul_le_mul_of_nonneg_left hu.2.1.le ht.1.le).trans
      (mul_sin_le_norm_sin hu.1.1 hu.1.2 ht)
  · have := re_sin_pos (hre u hu t ht).1 (hre u hu t ht).2
    rw [h] at this
    exact lt_irrefl _ this
  · refine (abs_im_logSine_le _).trans ?_
    have := hre u hu t ht
    gcongr
    rw [abs_le]
    constructor <;> linarith

/-- For real numbers between `0` and `1` the log-sine integral is an integral of the real function
`log sin`. -/
theorem logSineIntegral_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logSineIntegral x = ((π⁻¹ * ∫ u in (0 : ℝ)..π * x, Real.log (Real.sin u) : ℝ) : ℂ) := by
  rw [← mul_integral_log_sin_ofReal h0 h1, logSineIntegral]
  rcases h0.eq_or_lt with rfl | hx
  · rw [ofReal_zero, zero_mul, zero_mul]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton 1).ae_notMem MeasureTheory.volume] with t ht ht'
  rw [uIoc_of_le zero_le_one] at ht'
  have h : t * x < 1 :=
    (mul_le_of_le_one_right ht'.1.le h1).trans_lt (lt_of_le_of_ne ht'.2 ht)
  exact logSine_eq_log_sin (by simpa using mul_pos ht'.1 hx) (by simpa using h)

/-- The derivative of the phase function outside the real line. -/
theorem hasDerivAt_phaseFunction {τ κ : Fin 4 → ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (phaseFunction τ κ)
      (π * I - ∑ a, logSine (w - τ a) + ∑ a, logSine (κ a - w)) w := by
  have h₁ (a : Fin 4) : HasDerivAt (fun w : ℂ => logSineIntegral (w - τ a))
      (logSine (w - τ a)) w :=
    (hasDerivAt_logSineIntegral_of_im_ne_zero (v := w - τ a) (by simpa)).comp_sub_const w _
  have h₂ (a : Fin 4) : HasDerivAt (fun w : ℂ => logSineIntegral (κ a - w))
      (-logSine (κ a - w)) w :=
    (hasDerivAt_logSineIntegral_of_im_ne_zero (v := κ a - w) (by simpa)).comp_const_sub _ w
  refine ((((hasDerivAt_id w).const_mul ((π : ℂ) * I)).sub
    (HasDerivAt.fun_sum fun a _ => h₁ a)).sub (HasDerivAt.fun_sum fun a _ => h₂ a)).congr_deriv ?_
  rw [mul_one, Finset.sum_neg_distrib, sub_neg_eq_add]

end Published.SixJ
