/-
Integrals of logarithms of the sine along segments that begin at zero.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Integrals of logarithms of the sine

Let `f` be a holomorphic branch of `log sin (π u)` on the segments from `0` to the points `v` of an
open set, without the point `0` itself. Then the integral of `f` along the segment from `0` to `v`
is an antiderivative of `f`. For real `v` between `0` and `1`, and the principal value of the
logarithm, it is an integral of the real function `log sin`.

* `Published.SixJ.hasDerivAt_mul_integral`
* `Published.SixJ.two_mul_sin_pi_mul`
* `Published.SixJ.mul_integral_log_sin_ofReal`
-/

open MeasureTheory Set Filter Topology

open scoped Real Interval

namespace Published.SixJ

/-- The sine is bounded by the exponential of the absolute value. -/
theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat,
    div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  have h (u : ℂ) (hu : ‖u‖ = ‖z‖) : ‖Complex.exp u‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp, ← hu]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  linarith [h (-z * Complex.I) (by simp), h (z * Complex.I) (by simp)]

/-- The cosine is bounded by the exponential of the absolute value. -/
theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  have h (u : ℂ) (hu : ‖u‖ = ‖z‖) : ‖Complex.exp u‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp, ← hu]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  linarith [h (-z * Complex.I) (by simp), h (z * Complex.I) (by simp)]

/-- A bound for a logarithm `x` of the sine of `π t u`. -/
theorem norm_le_of_exp_eq_sin {u x : ℂ} {m M K t : ℝ} (hm : 0 < m) (hM : ‖u‖ ≤ M)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hlow : t * m ≤ ‖Complex.sin (π * (t * u))‖)
    (hexp : Complex.exp x = Complex.sin (π * (t * u))) (him : |x.im| ≤ K) :
    ‖x‖ ≤ |Real.log t| + (|Real.log m| + π * M + K) := by
  have hup : ‖Complex.sin (π * (t * u))‖ ≤ Real.exp (π * M) := by
    refine (norm_sin_le_exp _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hM)
      Real.pi_nonneg
  have hpos : 0 < ‖Complex.sin (π * (t * u))‖ := (mul_pos ht.1 hm).trans_le hlow
  have hre : x.re = Real.log ‖Complex.sin (π * (t * u))‖ := by
    rw [← hexp, Complex.norm_exp, Real.log_exp]
  have h2 := Real.log_le_log (mul_pos ht.1 hm) hlow
  have h3 := Real.log_le_log hpos hup
  rw [Real.log_exp] at h3
  rw [Real.log_mul ht.1.ne' hm.ne'] at h2
  have h4 : |x.re| ≤ |Real.log t| + |Real.log m| + π * M := by
    have := neg_abs_le (Real.log t)
    have := neg_abs_le (Real.log m)
    have := abs_nonneg (Real.log t)
    have := abs_nonneg (Real.log m)
    have : 0 ≤ π * M := mul_nonneg Real.pi_nonneg ((norm_nonneg _).trans hM)
    rw [hre, abs_le]
    constructor <;> linarith
  linarith [Complex.norm_le_abs_re_add_abs_im x]

/-- Let `f` be a holomorphic branch of `log sin (π u)` on the segments from `0` to the points of a
neighbourhood of `v`, without `0`. Then the integral of `f` along the segment from `0` to `v` has
the derivative `f v`. -/
theorem hasDerivAt_mul_integral {f : ℂ → ℂ} (hmeas : Measurable f) {v : ℂ} {s : Set ℂ}
    (hs : s ∈ 𝓝 v) {m M K : ℝ} (hm : 0 < m) (hM : ∀ u ∈ s, ‖u‖ ≤ M)
    (hlow : ∀ u ∈ s, ∀ t ∈ Ioc (0 : ℝ) 1, t * m ≤ ‖Complex.sin (π * (t * u))‖)
    (hexp : ∀ u ∈ s, ∀ t ∈ Ioc (0 : ℝ) 1, Complex.exp (f (t * u)) = Complex.sin (π * (t * u)))
    (him : ∀ u ∈ s, ∀ t ∈ Ioc (0 : ℝ) 1, |(f (t * u)).im| ≤ K)
    (hf : ∀ u ∈ s, ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f
      (π * Complex.cos (π * (t * u)) / Complex.sin (π * (t * u))) (t * u)) :
    HasDerivAt (fun v : ℂ => v * ∫ t in (0 : ℝ)..1, f (t * v)) (f v) v := by
  have hvs : v ∈ s := mem_of_mem_nhds hs
  have hM0 : 0 ≤ M := (norm_nonneg v).trans (hM v hvs)
  let F' : ℂ → ℝ → ℂ := fun u t => f (t * u) +
    u * (t * (π * Complex.cos (π * (t * u)) / Complex.sin (π * (t * u))))
  have hmeas' (u : ℂ) : Measurable fun t : ℝ => f (t * u) :=
    hmeas.comp (by fun_prop)
  have hlog : IntervalIntegrable (fun t => |Real.log t|) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.abs
  set L := |Real.log m| + π * M + K
  set L' := M * (Real.exp (π * M) * π / m)
  have hb₀ (u : ℂ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖f (t * u)‖ ≤ |Real.log t| + L :=
    norm_le_of_exp_eq_sin hm (hM u hu) ht (hlow u hu t ht) (hexp u hu t ht) (him u hu t ht)
  have hb (u : ℂ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖F' u t‖ ≤ |Real.log t| + (L + L') := by
    rw [← add_assoc]
    refine (norm_add_le _ _).trans (add_le_add (hb₀ u hu t ht) ?_)
    have hup : ‖Complex.cos (π * (t * u))‖ ≤ Real.exp (π * M) := by
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_nonneg, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hM u hu)) Real.pi_nonneg
    have hsin := (mul_pos ht.1 hm).trans_le (hlow u hu t ht)
    have ht0 := ht.1
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg, Real.norm_of_nonneg ht0.le]
    refine mul_le_mul (hM u hu) ?_ (by positivity) hM0
    rw [mul_div_assoc', div_le_div_iff₀ hsin hm]
    calc t * (π * ‖Complex.cos (π * (t * u))‖) * m
        = ‖Complex.cos (π * (t * u))‖ * π * (t * m) := by ring
      _ ≤ Real.exp (π * M) * π * ‖Complex.sin (π * (t * u))‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hup Real.pi_nonneg) (hlow u hu t ht)
            (by positivity) (by positivity)
  have hint : IntervalIntegrable (fun t : ℝ => v * f (t * v)) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ v
    refine (hlog.add (intervalIntegrable_const (c := L))).mono_fun
      (hmeas' v).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact (hb₀ v hvs t ht).trans (le_abs_self _)
  have hd (u : ℂ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℂ => u * f (t * u)) (F' u t) u := by
    have h := (hf u hu t ht).comp u ((hasDerivAt_id u).const_mul (t : ℂ))
    refine ((hasDerivAt_id u).mul h).congr_deriv ?_
    simp only [id, Function.comp, F']
    ring
  have hd' (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => (t : ℂ) * f (t * v)) (F' v t) t := by
    have h := (hf v hvs t ht).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const v)
    refine ((hasDerivAt_id (t : ℂ)).mul h).comp_ofReal.congr_deriv ?_
    simp only [id, Function.comp, F']
    ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (u : ℂ) (t : ℝ) => u * f (t * u)) (F' := F')
    (bound := fun t => |Real.log t| + (L + L')) hs
    (Eventually.of_forall fun u => ((hmeas' u).const_mul u).aestronglyMeasurable) hint
    ((hmeas' v).add (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t ht u hu => hb u hu t (by rwa [uIoc_of_le zero_le_one] at ht))
    (hlog.add intervalIntegrable_const)
    (ae_of_all _ fun t ht u hu => hd u hu t (by rwa [uIoc_of_le zero_le_one] at ht))
  have hftc : ∫ t in (0 : ℝ)..1, F' v t = f v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun t : ℝ => (t : ℂ) * f (t * v)) (f' := F' v) ?_
      (fun t ht => hd' t ⟨ht.1, ht.2.le⟩) key.1
    · simpa using h
    · intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · have h0' : ((0 : ℝ) : ℂ) * f ((0 : ℝ) * v) = 0 := by simp
        rw [ContinuousWithinAt, h0']
        have hlim : Tendsto (fun t : ℝ => |t * Real.log t| + t * L) (𝓝[Icc 0 1] 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => |t * Real.log t| + t * L :=
            Real.continuous_mul_log.abs.add (continuous_id.mul continuous_const)
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with rfl | ht0
        · simp
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, abs_mul, abs_of_nonneg ht.1,
            ← mul_add]
          exact mul_le_mul_of_nonneg_left (hb₀ v hvs t ⟨ht0, ht.2⟩) ht.1
      · exact (hd' t ⟨ht0, ht.2⟩).continuousAt.continuousWithinAt
  have h := key.2
  rw [hftc] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  exact (intervalIntegral.integral_const_mul _ _).symm

section

open Complex

/-- The identity behind the formula for the logarithm of the sine. -/
theorem two_mul_sin_pi_mul {i : ℂ} (hi : i = I ∨ i = -I) (u : ℂ) :
    2 * sin (π * u) = (1 - exp (2 * π * i * u)) * exp (-(π * i * (u - 1 / 2))) := by
  have h (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : exp (ε * (π / 2) * I) = ε * I := by
    rcases hε with rfl | rfl
    · rw [one_mul, exp_mul_I, cos_pi_div_two, sin_pi_div_two, zero_add]
    · rw [exp_mul_I, neg_one_mul, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, zero_add]
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ i = ε * I := by
    rcases hi with rfl | rfl
    · exact ⟨1, Or.inl rfl, (one_mul I).symm⟩
    · exact ⟨-1, Or.inr rfl, (neg_one_mul I).symm⟩
  have h₁ : exp (-(π * (ε * I) * (u - 1 / 2))) = ε * I * exp (-(π * u) * (ε * I)) := by
    rw [show -(π * (ε * I) * (u - 1 / 2)) = ε * (π / 2) * I + -(π * u) * (ε * I) by ring, exp_add,
      h ε hε]
  have h₂ : exp (2 * π * (ε * I) * u) * exp (-(π * u) * (ε * I)) = exp (π * u * (ε * I)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h₁, sub_mul, one_mul, mul_left_comm (exp _) (ε * I), h₂, sin]
  rcases hε with rfl | rfl
  · simp only [one_mul]
    ring
  · ring_nf

/-- For real numbers between `0` and `1` this identity gives the principal logarithm of the sine. -/
theorem log_one_sub_exp_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    log (1 - exp (2 * π * I * x)) - π * I * (x - 1 / 2) - Real.log 2 = log (sin (π * x)) := by
  have hs : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right Real.pi_pos h1)
  have h := two_mul_sin_pi_mul (Or.inl rfl) (x : ℂ)
  have h' : 1 - exp (2 * π * I * x) =
      ((2 * Real.sin (π * x) : ℝ) : ℂ) * exp (π * I * (x - 1 / 2)) := by
    have h₂ : ((2 * Real.sin (π * x) : ℝ) : ℂ) = 2 * sin (π * x) := by
      push_cast
      rfl
    rw [h₂, h, mul_assoc (1 - _), ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have him : (π * I * (x - 1 / 2) : ℂ).im = π * (x - 1 / 2) := by simp
  rw [h', log_ofReal_mul (by positivity) (exp_ne_zero _), log_exp, Real.log_mul two_ne_zero hs.ne',
    ofReal_add, ofReal_log hs.le]
  · push_cast
    ring
  · rw [him]
    nlinarith [Real.pi_pos]
  · rw [him]
    nlinarith [Real.pi_pos]

end

/-- For real numbers between `0` and `1` the integral is one of the real function `log sin`. -/
theorem mul_integral_log_sin_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (x : ℂ) * ∫ t in (0 : ℝ)..1, Complex.log (Complex.sin (π * (t * x))) =
      ((π⁻¹ * ∫ u in (0 : ℝ)..π * x, Real.log (Real.sin u) : ℝ) : ℂ) := by
  have h : ∫ t in (0 : ℝ)..1, Complex.log (Complex.sin (π * (t * x))) =
      ((∫ t in (0 : ℝ)..1, Real.log (Real.sin (π * x * t)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hs : 0 ≤ Real.sin (π * x * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (by positivity) ht.1) (by nlinarith [Real.pi_pos, mul_le_one₀ h1 ht.1 ht.2])
    simp only [Complex.ofReal_log hs]
    push_cast
    ring_nf
  have h' := intervalIntegral.mul_integral_comp_mul_left (f := fun u => Real.log (Real.sin u))
    (c := π * x) (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h'
  rw [h, ← Complex.ofReal_mul, ← h', mul_assoc, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- The integral from `0` to `1`. -/
theorem integral_log_sin_pi_mul :
    ∫ t in (0 : ℝ)..1, Complex.log (Complex.sin (π * t)) = -Real.log 2 := by
  have h := mul_integral_log_sin_ofReal zero_le_one le_rfl
  rw [mul_one, integral_log_sin_zero_pi, mul_comm π⁻¹, mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero,
    mul_one] at h
  simpa using h

/-- The same integral, in terms of the identity for the sine. -/
theorem integral_log_one_sub_exp_sub :
    ∫ t in (0 : ℝ)..1, (Complex.log (1 - Complex.exp (2 * π * Complex.I * t)) -
      π * Complex.I * (t - 1 / 2) - Real.log 2) = -Real.log 2 := by
  rw [← integral_log_sin_pi_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton 1).ae_notMem volume] with t ht ht'
  rw [uIoc_of_le zero_le_one] at ht'
  exact log_one_sub_exp_sub ht'.1 (lt_of_le_of_ne ht'.2 ht)

end Published.SixJ
