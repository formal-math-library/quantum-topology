import Canon.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

section

/-
Lemmas on the Lobachevsky function.
-/

/-!
# Lemmas on the Lobachevsky function

The integrand `log |2 sin t|` of the Lobachevsky function `Λ` is integrable on every interval;
`Λ` is odd and `π`-periodic, vanishes at `0`, `π/2` and `π`, and satisfies the duplication
formula `Λ(2θ) = 2 Λ(θ) + 2 Λ(θ + π/2)`, whence `Λ(π/6) = (3/2) Λ(π/3)`; the duplication
formula is the case `n = 2` of the multiplication formula `Λ(nθ) = n ∑_{k<n} Λ(θ + kπ/n)`,
which comes from the factorisation of `xⁿ - yⁿ` over the `n`-th roots of unity.  The Fourier
series `Λ(θ) = (1/2) ∑ sin (2nθ) / n²` is obtained by integrating the real part of the power
series of `-log (1 - r e^{2it})` term by term and letting `r` tend to `1`.  The integral
`∫_0^{π/3} log (1 - 1 / (4 cos² θ)) dθ = -2 Λ(π/3)` is the one that computes the volume of the
regular ideal tetrahedron.

## Main results

* `Hyperbolic.intervalIntegrable_log_abs_two_mul_sin`: integrability of the integrand.
* `Hyperbolic.lobachevsky_neg`, `Hyperbolic.lobachevsky_add_pi`: `Λ` is odd and `π`-periodic.
* `Hyperbolic.lobachevsky_two_mul`: the duplication formula.
* `Hyperbolic.lobachevsky_pi_div_six`: `Λ(π/6) = (3/2) Λ(π/3)`.
* `Hyperbolic.lobachevsky_nat_mul`: the multiplication formula
  `Λ(nθ) = n ∑_{k=0}^{n-1} Λ(θ + kπ/n)`.
* `Hyperbolic.integral_log_one_sub_inv_four_mul_cos_sq`: the integral over `[0, π/3]`.
* `Hyperbolic.hasSum_lobachevsky`: the Fourier series `Λ(θ) = (1/2) ∑_{n ≥ 1} sin (2nθ) / n²`.
-/

namespace Hyperbolic

open Real MeasureTheory intervalIntegral

/-- Almost everywhere, `log |2 sin t| = log 2 + log (sin t)`: the two sides differ only at the
multiples of `π`. -/
theorem ae_log_abs_two_mul_sin :
    (fun t : ℝ => log |2 * sin t|) =ᵐ[volume] fun t => log 2 + log (sin t) := by
  have hZ : (Set.range fun n : ℤ => (n : ℝ) * π).Countable := Set.countable_range _
  filter_upwards [hZ.ae_notMem volume] with t ht
  have hs : sin t ≠ 0 := fun h => ht (Real.sin_eq_zero_iff.1 h)
  rw [Real.log_abs, Real.log_mul two_ne_zero hs]

/-- The integrand of the Lobachevsky function is integrable on every interval. -/
theorem intervalIntegrable_log_abs_two_mul_sin (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => log |2 * sin t|) volume a b := by
  have h : IntervalIntegrable (fun t : ℝ => log 2 + log (sin t)) volume a b :=
    intervalIntegrable_const.add intervalIntegrable_log_sin
  exact h.congr_ae (ae_restrict_of_ae ae_log_abs_two_mul_sin.symm)

/-- The integral in the Lobachevsky function in terms of the integral of `log ∘ sin`. -/
theorem integral_log_abs_two_mul_sin (a b : ℝ) :
    ∫ t in a..b, log |2 * sin t| = (b - a) * log 2 + ∫ t in a..b, log (sin t) := by
  have h : ∫ t in a..b, (log 2 + log (sin t)) = (∫ _ in a..b, log 2) + ∫ t in a..b, log (sin t) :=
    integral_add intervalIntegrable_const intervalIntegrable_log_sin
  rw [integral_congr_ae (ae_log_abs_two_mul_sin.mono fun t ht _ => ht), h,
    intervalIntegral.integral_const, smul_eq_mul]

/-- The integral of the integrand of the Lobachevsky function between two points. -/
theorem integral_log_abs_two_mul_sin_eq_sub (a b : ℝ) :
    ∫ t in a..b, log |2 * sin t| = lobachevsky a - lobachevsky b := by
  have h := integral_interval_sub_left (intervalIntegrable_log_abs_two_mul_sin 0 b)
    (intervalIntegrable_log_abs_two_mul_sin 0 a)
  rw [lobachevsky, lobachevsky, ← h]
  ring

/-- `Λ(0) = 0`. -/
theorem lobachevsky_zero : lobachevsky 0 = 0 := by
  simp [lobachevsky]

/-- The Lobachevsky function in terms of the integral of `log ∘ sin`. -/
theorem lobachevsky_eq (θ : ℝ) :
    lobachevsky θ = -(θ * log 2 + ∫ t in (0 : ℝ)..θ, log (sin t)) := by
  rw [lobachevsky, integral_log_abs_two_mul_sin, sub_zero]

/-- `Λ(π/2) = 0`. -/
theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 := by
  rw [lobachevsky_eq, integral_log_sin_zero_pi_div_two]
  ring

/-- `Λ(π) = 0`. -/
theorem lobachevsky_pi : lobachevsky π = 0 := by
  rw [lobachevsky_eq, integral_log_sin_zero_pi]
  ring

/-- The Lobachevsky function is odd. -/
theorem lobachevsky_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ := by
  have h := integral_comp_neg (a := 0) (b := θ) fun t : ℝ => log |2 * sin t|
  simp only [Real.sin_neg, mul_neg, abs_neg, neg_zero] at h
  rw [lobachevsky, lobachevsky, integral_symm (-θ) 0, ← h]

/-- The integrand of the Lobachevsky function has period `π`. -/
theorem periodic_log_abs_two_mul_sin : Function.Periodic (fun t : ℝ => log |2 * sin t|) π := by
  intro t
  simp only [Real.sin_add_pi, mul_neg, abs_neg]

/-- The Lobachevsky function has period `π`. -/
theorem lobachevsky_add_pi (θ : ℝ) : lobachevsky (θ + π) = lobachevsky θ := by
  have h1 : ∫ t in θ..θ + π, log |2 * sin t| = ∫ t in (0 : ℝ)..0 + π, log |2 * sin t| :=
    periodic_log_abs_two_mul_sin.intervalIntegral_add_eq θ 0
  rw [integral_log_abs_two_mul_sin_eq_sub, integral_log_abs_two_mul_sin_eq_sub, zero_add,
    lobachevsky_zero, lobachevsky_pi] at h1
  linarith

/-- Almost everywhere, `log |2 sin 2x| = log |2 sin x| + log |2 sin (x + π/2)|`, by the double
angle formula. -/
theorem ae_log_abs_two_mul_sin_two_mul :
    (fun x : ℝ => log |2 * sin (2 * x)|) =ᵐ[volume]
      fun x => log |2 * sin x| + log |2 * sin (x + π / 2)| := by
  have hZ : (Set.range fun n : ℤ => (n : ℝ) * π).Countable := Set.countable_range _
  have hZ' : (Set.range fun n : ℤ => (2 * (n : ℝ) + 1) * π / 2).Countable := Set.countable_range _
  filter_upwards [hZ.ae_notMem volume, hZ'.ae_notMem volume] with x hx hx'
  have hs : sin x ≠ 0 := fun h => hx (Real.sin_eq_zero_iff.1 h)
  have hc : cos x ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    exact hx' ⟨k, hk.symm⟩
  rw [Real.sin_add_pi_div_two, Real.sin_two_mul, Real.log_abs, Real.log_abs, Real.log_abs,
    ← Real.log_mul (mul_ne_zero two_ne_zero hs) (mul_ne_zero two_ne_zero hc)]
  congr 1
  ring

/-- The duplication formula `Λ(2θ) = 2 Λ(θ) + 2 Λ(θ + π/2)`. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    lobachevsky (2 * θ) = 2 * lobachevsky θ + 2 * lobachevsky (θ + π / 2) := by
  have h1 : ∫ u in (0 : ℝ)..2 * θ, log |2 * sin u| =
      2 * ∫ x in (0 : ℝ)..θ, log |2 * sin (2 * x)| := by
    have := smul_integral_comp_mul_left (a := 0) (b := θ) (fun u : ℝ => log |2 * sin u|) 2
    simpa using this.symm
  have h2 : ∫ x in (0 : ℝ)..θ, log |2 * sin (2 * x)| =
      (∫ x in (0 : ℝ)..θ, log |2 * sin x|) + ∫ x in (0 : ℝ)..θ, log |2 * sin (x + π / 2)| := by
    rw [integral_congr_ae (ae_log_abs_two_mul_sin_two_mul.mono fun t ht _ => ht)]
    refine integral_add (intervalIntegrable_log_abs_two_mul_sin 0 θ) ?_
    have h := (intervalIntegrable_log_abs_two_mul_sin (0 + π / 2) (θ + π / 2)).comp_add_right
      (π / 2)
    simpa using h
  have h3 : ∫ x in (0 : ℝ)..θ, log |2 * sin (x + π / 2)| =
      ∫ u in (π / 2)..θ + π / 2, log |2 * sin u| := by
    have := integral_comp_add_right (a := 0) (b := θ) (fun u : ℝ => log |2 * sin u|) (π / 2)
    simpa using this
  rw [integral_log_abs_two_mul_sin_eq_sub, lobachevsky_zero] at h1
  rw [integral_log_abs_two_mul_sin_eq_sub, lobachevsky_pi_div_two] at h3
  rw [integral_log_abs_two_mul_sin_eq_sub, lobachevsky_zero, h3] at h2
  linarith

/-- `Λ(π/6) = (3/2) Λ(π/3)`. -/
theorem lobachevsky_pi_div_six : lobachevsky (π / 6) = 3 / 2 * lobachevsky (π / 3) := by
  have h := lobachevsky_two_mul (π / 6)
  have h1 : 2 * (π / 6) = π / 3 := by ring
  have h2 : π / 6 + π / 2 = -(π / 3) + π := by ring
  rw [h1, h2, lobachevsky_add_pi, lobachevsky_neg] at h
  linarith

/-- For `0 < θ < π/3`, by `sin 3θ = sin θ (4 cos² θ - 1)`:
`log (1 - 1 / (4 cos² θ)) = log |2 sin 3θ| - log |2 sin θ| - 2 log |2 sin (θ + π/2)|`. -/
theorem log_one_sub_inv_four_mul_cos_sq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 3) :
    log (1 - 1 / (4 * cos θ ^ 2)) =
      log |2 * sin (3 * θ)| - log |2 * sin θ| - 2 * log |2 * sin (θ + π / 2)| := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 1 / 2 < cos θ := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two h0.le (by linarith [pi_pos]) h1
  have hc0 : 0 < cos θ := by linarith
  have hs3 : 0 < sin (3 * θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : sin (3 * θ) = sin θ * (4 * cos θ ^ 2 - 1) := by
    rw [sin_three_mul]
    linear_combination (-4 * sin θ) * sin_sq_add_cos_sq θ
  rw [sin_add_pi_div_two, abs_of_pos (by positivity), abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  have e1 : 1 - 1 / (4 * cos θ ^ 2) = 2 * sin (3 * θ) / (2 * sin θ * (2 * cos θ) ^ 2) := by
    rw [h3]
    field_simp
    ring
  have e2 : log (2 * sin θ * (2 * cos θ) ^ 2) = log (2 * sin θ) + 2 * log (2 * cos θ) := by
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    ring
  rw [e1, log_div (by positivity) (by positivity), e2]
  ring

/-- Almost everywhere on `[0, π/3]`, the integrand `log (1 - 1 / (4 cos² θ))` is a combination
of translates and dilates of the integrand of the Lobachevsky function. -/
theorem ae_log_one_sub_inv_four_mul_cos_sq :
    (fun θ : ℝ => log |2 * sin (3 * θ)| - log |2 * sin θ| - 2 * log |2 * sin (θ + π / 2)|)
      =ᵐ[volume.restrict (Set.uIoc 0 (π / 3))] fun θ => log (1 - 1 / (4 * cos θ ^ 2)) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [(Set.countable_singleton (π / 3)).ae_notMem volume] with θ hθ hmem
  rw [Set.uIoc_of_le (by positivity)] at hmem
  exact (log_one_sub_inv_four_mul_cos_sq hmem.1 (lt_of_le_of_ne hmem.2 hθ)).symm

/-- The combination of translates and dilates of the integrand of the Lobachevsky function that
computes `log (1 - 1 / (4 cos² θ))` is integrable on every interval. -/
theorem intervalIntegrable_log_abs_combination (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ => log |2 * sin (3 * θ)| - log |2 * sin θ| - 2 * log |2 * sin (θ + π / 2)|)
      volume a b := by
  have h1 : IntervalIntegrable (fun θ : ℝ => log |2 * sin (3 * θ)|) volume a b := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (3 * a) (3 * b)).comp_mul_left (c := 3)
    simpa using h
  have h2 : IntervalIntegrable (fun θ : ℝ => log |2 * sin (θ + π / 2)|) volume a b := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (a + π / 2) (b + π / 2)).comp_add_right
      (π / 2)
    simpa using h
  exact (h1.sub (intervalIntegrable_log_abs_two_mul_sin a b)).sub (h2.const_mul 2)

/-- The function `log (1 - 1 / (4 cos² θ))` is integrable on `[0, π/3]`, although it tends to
`-∞` at `π/3`. -/
theorem intervalIntegrable_log_one_sub_inv_four_mul_cos_sq :
    IntervalIntegrable (fun θ : ℝ => log (1 - 1 / (4 * cos θ ^ 2))) volume 0 (π / 3) :=
  (intervalIntegrable_log_abs_combination 0 (π / 3)).congr_ae ae_log_one_sub_inv_four_mul_cos_sq

/-- **The integral behind the volume of the regular ideal tetrahedron**:
`∫_0^{π/3} log (1 - 1 / (4 cos² θ)) dθ = -2 Λ(π/3)`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq :
    ∫ θ in (0 : ℝ)..π / 3, log (1 - 1 / (4 * cos θ ^ 2)) = -2 * lobachevsky (π / 3) := by
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (π / 3) →
      log (1 - 1 / (4 * cos θ ^ 2)) =
        log |2 * sin (3 * θ)| - log |2 * sin θ| - 2 * log |2 * sin (θ + π / 2)| := by
    have h := ae_log_one_sub_inv_four_mul_cos_sq
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h
    filter_upwards [h] with θ hθ hmem
    exact (hθ hmem).symm
  have h1 : IntervalIntegrable (fun θ : ℝ => log |2 * sin (3 * θ)|) volume 0 (π / 3) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (3 * 0) (3 * (π / 3))).comp_mul_left
      (c := 3)
    simpa using h
  have h2 : IntervalIntegrable (fun θ : ℝ => log |2 * sin (θ + π / 2)|) volume 0 (π / 3) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (0 + π / 2)
      (π / 3 + π / 2)).comp_add_right (π / 2)
    simpa using h
  have e1 : ∫ θ in (0 : ℝ)..π / 3, log |2 * sin (3 * θ)| = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 3)
      (fun u : ℝ => log |2 * sin u|) (c := 3) (by norm_num)
    rw [h, integral_log_abs_two_mul_sin_eq_sub]
    have e : (3 : ℝ) * (π / 3) = π := by ring
    rw [mul_zero, e, lobachevsky_zero, lobachevsky_pi]
    simp
  have e2 : ∫ θ in (0 : ℝ)..π / 3, log |2 * sin (θ + π / 2)| = 3 / 2 * lobachevsky (π / 3) := by
    have h := integral_comp_add_right (a := 0) (b := π / 3) (fun u : ℝ => log |2 * sin u|)
      (π / 2)
    rw [h, integral_log_abs_two_mul_sin_eq_sub, zero_add, lobachevsky_pi_div_two]
    have e : π / 3 + π / 2 = -(π / 6) + π := by ring
    rw [e, lobachevsky_add_pi, lobachevsky_neg, lobachevsky_pi_div_six]
    ring
  rw [integral_congr_ae hae, integral_sub (h1.sub (intervalIntegrable_log_abs_two_mul_sin 0 _))
    (h2.const_mul 2), integral_sub h1 (intervalIntegrable_log_abs_two_mul_sin 0 _),
    intervalIntegral.integral_const_mul, e1, e2, integral_log_abs_two_mul_sin_eq_sub,
    lobachevsky_zero]
  ring

/-! ### The multiplication formula -/

/-- For a primitive `n`-th root of unity `ζ`, the difference `xⁿ - yⁿ` is the product of the
factors `x - ζᵏ y` over `k < n`. -/
theorem pow_sub_pow_eq_prod_range {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (x y : ℂ) : x ^ n - y ^ n = ∏ k ∈ Finset.range n, (x - ζ ^ k * y) := by
  have : NeZero n := ⟨hn.ne'⟩
  have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (Finset.range n).image (ζ ^ ·) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact ⟨i, Finset.mem_range.2 hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hζ.pow_sub_pow_eq_prod_sub_mul x y hn, himg, Finset.prod_image]
  intro i hi j hj h
  exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

/-- The norm of `e^{it} - e^{-it}` is `|2 sin t|`. -/
theorem norm_exp_sub_exp_neg (t : ℝ) :
    ‖Complex.exp (t * Complex.I) - Complex.exp (-(t * Complex.I))‖ = |2 * sin t| := by
  have h : Complex.exp (t * Complex.I) - Complex.exp (-(t * Complex.I)) =
      2 * Complex.I * ((sin t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Complex.exp (t * Complex.I) - Complex.exp (-(t * Complex.I))) * hI
  rw [h, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two, mul_one,
    abs_mul, abs_two, Real.norm_eq_abs]

/-- The product formula for the sine: `|2 sin (n u)|` is the product of the `|2 sin (u + kπ/n)|`
over `k < n`. -/
theorem abs_two_mul_sin_nat_mul {n : ℕ} (hn : 0 < n) (u : ℝ) :
    |2 * sin (n * u)| = ∏ k ∈ Finset.range n, |2 * sin (u + k * π / n)| := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hζ := (Complex.isPrimitiveRoot_exp n hn.ne').inv
  have key := pow_sub_pow_eq_prod_range hn hζ (Complex.exp (u * Complex.I))
    (Complex.exp (-(u * Complex.I)))
  have hL : Complex.exp (u * Complex.I) ^ n - Complex.exp (-(u * Complex.I)) ^ n =
      Complex.exp (((n * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((n * u : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have hR : ∀ k : ℕ, Complex.exp (u * Complex.I) -
      (Complex.exp (2 * π * Complex.I / n))⁻¹ ^ k * Complex.exp (-(u * Complex.I)) =
      Complex.exp (((-(k * π / n) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((u + k * π / n : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((u + k * π / n : ℝ) : ℂ) * Complex.I))) := by
    intro k
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    · push_cast
      ring
    · push_cast
      field_simp
      ring
  rw [hL] at key
  have key2 := congrArg norm key
  rw [norm_exp_sub_exp_neg, norm_prod] at key2
  rw [key2]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hR k, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_sub_exp_neg]

/-- Almost everywhere, `log |2 sin (n u)|` is the sum of the `log |2 sin (u + kπ/n)|` over
`k < n`: the two sides differ only at the multiples of `π/n`. -/
theorem ae_log_abs_two_mul_sin_nat_mul {n : ℕ} (hn : 0 < n) :
    (fun u : ℝ => log |2 * sin (n * u)|) =ᵐ[volume]
      fun u => ∑ k ∈ Finset.range n, log |2 * sin (u + k * π / n)| := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hZ : (Set.range fun j : ℤ => (j : ℝ) * π / n).Countable := Set.countable_range _
  filter_upwards [hZ.ae_notMem volume] with u hu
  have hs : sin (n * u) ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h
    exact hu ⟨j, by
      change (j : ℝ) * π / n = u
      rw [hj, mul_div_cancel_left₀ u hn0]⟩
  have h0 : |2 * sin (n * u)| ≠ 0 := abs_ne_zero.2 (mul_ne_zero two_ne_zero hs)
  rw [abs_two_mul_sin_nat_mul hn u] at h0 ⊢
  exact Real.log_prod fun k hk => (Finset.prod_ne_zero_iff.1 h0) k hk

/-- The sum of the values of the Lobachevsky function at the multiples `kπ/n`, `k < n`, of
`π/n` vanishes. -/
theorem sum_lobachevsky_mul_pi_div (n : ℕ) :
    ∑ k ∈ Finset.range n, lobachevsky (k * π / n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hrefl := Finset.sum_range_reflect (fun k : ℕ => lobachevsky (k * π / n)) n
  have hneg : ∀ j ∈ Finset.range n, lobachevsky (((n - 1 - j : ℕ) : ℝ) * π / n) =
      -lobachevsky (((j + 1 : ℕ) : ℝ) * π / n) := by
    intro j hj
    have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
    have h1 : ((n - 1 - j : ℕ) : ℝ) * π / n = -(((j + 1 : ℕ) : ℝ) * π / n) + π := by
      have h2 : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        rw [Nat.sub_sub, Nat.add_comm 1 j, Nat.cast_sub hj']
      rw [h2]
      field_simp
      ring
    rw [h1, lobachevsky_add_pi, lobachevsky_neg]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hrefl
  have hsucc := Finset.sum_range_succ (fun k : ℕ => lobachevsky (k * π / n)) n
  have hsucc' := Finset.sum_range_succ' (fun k : ℕ => lobachevsky (k * π / n)) n
  have hlast : lobachevsky ((n : ℝ) * π / n) = 0 := by
    rw [mul_div_cancel_left₀ π hn0]
    exact lobachevsky_pi
  have hfirst : lobachevsky (((0 : ℕ) : ℝ) * π / n) = 0 := by
    rw [Nat.cast_zero, zero_mul, zero_div, lobachevsky_zero]
  simp only [hlast, hfirst, add_zero] at hsucc hsucc'
  linarith

/-- **The multiplication formula for the Lobachevsky function** (the Kubert identities):
`Λ(nθ) = n ∑_{k=0}^{n-1} Λ(θ + kπ/n)`. -/
theorem lobachevsky_nat_mul (n : ℕ) (θ : ℝ) :
    lobachevsky (n * θ) = n * ∑ k ∈ Finset.range n, lobachevsky (θ + k * π / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lobachevsky_zero]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∫ t in (0 : ℝ)..n * θ, log |2 * sin t| =
      n * ∫ u in (0 : ℝ)..θ, log |2 * sin (n * u)| := by
    have := smul_integral_comp_mul_left (a := 0) (b := θ) (fun t : ℝ => log |2 * sin t|) (n : ℝ)
    simpa using this.symm
  have hint : ∀ k ∈ Finset.range n,
      IntervalIntegrable (fun u : ℝ => log |2 * sin (u + k * π / n)|) volume 0 θ := by
    intro k _
    have h := (intervalIntegrable_log_abs_two_mul_sin (0 + k * π / n)
      (θ + k * π / n)).comp_add_right (k * π / n)
    simpa using h
  have h2 : ∫ u in (0 : ℝ)..θ, log |2 * sin (n * u)| =
      ∑ k ∈ Finset.range n, (lobachevsky (k * π / n) - lobachevsky (θ + k * π / n)) := by
    rw [integral_congr_ae ((ae_log_abs_two_mul_sin_nat_mul hn).mono fun t ht _ => ht),
      integral_finsetSum hint]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := integral_comp_add_right (a := 0) (b := θ) (fun t : ℝ => log |2 * sin t|) (k * π / n)
    rw [this, integral_log_abs_two_mul_sin_eq_sub, zero_add]
  rw [integral_log_abs_two_mul_sin_eq_sub, lobachevsky_zero, h2, Finset.sum_sub_distrib,
    sum_lobachevsky_mul_pi_div] at h1
  linarith

/-! ### The Fourier series -/

section Fourier

open Filter Topology

/-- The power series `∑ rⁿ cos (2nt) / n = -(1/2) log (1 - 2r cos 2t + r²)` for `0 ≤ r < 1`:
the real part of the series of `-log (1 - z)` at `z = r e^{2it}`. -/
theorem hasSum_pow_mul_cos_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun n : ℕ => r ^ n * cos (2 * n * t) / n)
      (-(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2)) := by
  set z : ℂ := r * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) with hz
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr0]
  have hz1 : ‖z‖ < 1 := by rw [hnorm]; exact hr1
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz1)
  convert h using 1
  · funext n
    have hpow : z ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp (((2 * n * t : ℝ) : ℂ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hpow, Complex.div_natCast_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * r * cos (2 * t) + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_im,
        Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      have := Real.sin_sq_add_cos_sq (2 * t)
      nlinarith [this]
    rw [Complex.neg_re, Complex.log_re, ← hsq, Real.log_pow]
    push_cast
    ring

/-- The integral of `cos (2nt)` from `0` to `θ`, divided by `n`. -/
theorem integral_pow_mul_cos_div (r θ : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..θ, r ^ n * cos (2 * n * t) / n = r ^ n * sin (2 * n * θ) / (2 * n ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h2 : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn0
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := θ) (fun x : ℝ => cos x) h2
  rw [integral_cos, mul_zero, sin_zero, sub_zero, smul_eq_mul] at h
  have h' : ∫ t in (0 : ℝ)..θ, r ^ n * cos (2 * n * t) / n =
      r ^ n / n * ∫ t in (0 : ℝ)..θ, cos (2 * n * t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [h', h]
  field_simp

/-- Integrating the power series of `-(1/2) log (1 - 2r cos 2t + r²)` term by term. -/
theorem hasSum_pow_mul_sin_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => r ^ n * sin (2 * n * θ) / (2 * n ^ 2))
      (∫ t in (0 : ℝ)..θ, -(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := θ) (F := fun (n : ℕ) (t : ℝ) => r ^ n * cos (2 * n * t) / n)
    (f := fun t => -(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2)) (fun n _ => r ^ n)
    (fun n =>
      (by fun_prop : Continuous fun t : ℝ => r ^ n * cos (2 * n * t) / n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => ?_)
    (Eventually.of_forall fun t _ => summable_geometric_of_lt_one hr0 hr1)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => hasSum_pow_mul_cos_div hr0 hr1 t)
  · simpa only [integral_pow_mul_cos_div] using h
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hr0, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)]
    have hc := abs_cos_le_one (2 * n * t)
    have hp : 0 ≤ r ^ n := pow_nonneg hr0 n
    nlinarith

/-- The terms of the Fourier series of the Lobachevsky function are bounded by `1 / n²`. -/
theorem abs_pow_mul_sin_div_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) (n : ℕ) :
    |r ^ n * sin (2 * n * θ) / (2 * n ^ 2)| ≤ 1 / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hd : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hr0, abs_of_pos hd,
    div_le_div_iff₀ (by positivity) hn1]
  have hs := abs_sin_le_one (2 * n * θ)
  have hp : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hp0 : 0 ≤ r ^ n := pow_nonneg hr0 n
  have h1 : r ^ n * |sin (2 * n * θ)| ≤ 1 := by
    calc r ^ n * |sin (2 * n * θ)| ≤ 1 * 1 := mul_le_mul hp hs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  nlinarith

/-- Almost everywhere the sine does not vanish. -/
theorem ae_sin_ne_zero : ∀ᵐ t : ℝ, sin t ≠ 0 := by
  have hZ : (Set.range fun n : ℤ => (n : ℝ) * π).Countable := Set.countable_range _
  filter_upwards [hZ.ae_notMem volume] with t ht
  exact fun h => ht (Real.sin_eq_zero_iff.1 h)

/-- The function `1 - 2r cos 2t + r²` is `(1 - r)² + 4 r sin² t`. -/
theorem one_sub_two_mul_cos_add_sq (r t : ℝ) :
    1 - 2 * r * cos (2 * t) + r ^ 2 = (1 - r) ^ 2 + 4 * r * sin t ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']
  ring

/-- A bound for `log (1 - 2r cos 2t + r²)`, uniform in `r` between `1/2` and `1`. -/
theorem abs_log_one_sub_two_mul_cos_add_sq_le {r t : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (ht : sin t ≠ 0) :
    |log (1 - 2 * r * cos (2 * t) + r ^ 2)| ≤ log 5 + log 2 + 2 * |log (|2 * sin t|)| := by
  rw [one_sub_two_mul_cos_add_sq]
  have hs : 0 < sin t ^ 2 := by positivity
  have hs1 : sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hq1 : 2 * sin t ^ 2 ≤ (1 - r) ^ 2 + 4 * r * sin t ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have hq2 : (1 - r) ^ 2 + 4 * r * sin t ^ 2 ≤ 5 := by nlinarith
  have hq0 : 0 < (1 - r) ^ 2 + 4 * r * sin t ^ 2 := by linarith
  have hlog2 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have hlog5 : 0 ≤ log 5 := Real.log_nonneg (by norm_num)
  have hL : log (2 * sin t ^ 2) = 2 * log |2 * sin t| - log 2 := by
    have h2 : 2 * sin t ^ 2 = |2 * sin t| ^ 2 / 2 := by
      rw [sq_abs]
      ring
    rw [h2, Real.log_div (by positivity) two_ne_zero, Real.log_pow]
    push_cast
    ring
  have hup := Real.log_le_log hq0 hq2
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 2 * sin t ^ 2) hq1
  rw [hL] at hlow
  have habs := neg_abs_le (log |2 * sin t|)
  have habs0 := abs_nonneg (log |2 * sin t|)
  rw [abs_le]
  constructor <;> linarith

/-- **The Fourier series of the Lobachevsky function**:
`Λ(θ) = (1/2) ∑_{n ≥ 1} sin (2nθ) / n²`, for every real number `θ`. -/
theorem hasSum_lobachevsky (θ : ℝ) :
    HasSum (fun n : ℕ => sin (2 * n * θ) / (2 * n ^ 2)) (lobachevsky θ) := by
  have hbound : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  have hterm : ∀ n : ℕ, ‖sin (2 * n * θ) / (2 * (n : ℝ) ^ 2)‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    have h := abs_pow_mul_sin_div_le zero_le_one le_rfl θ n
    rwa [one_pow, one_mul] at h
  have hsummable : Summable fun n : ℕ => sin (2 * n * θ) / (2 * (n : ℝ) ^ 2) :=
    Summable.of_norm_bounded hbound hterm
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hL : Tendsto (fun r : ℝ => ∑' n : ℕ, r ^ n * sin (2 * n * θ) / (2 * n ^ 2)) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, sin (2 * n * θ) / (2 * n ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n => ?_) ?_
    · have hc : Continuous fun r : ℝ => r ^ n * sin (2 * n * θ) / (2 * n ^ 2) := by fun_prop
      have ht := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using ht
    · filter_upwards [hIoo] with r hr n
      exact abs_pow_mul_sin_div_le (by linarith [hr.1]) hr.2.le θ n
  have hR : Tendsto
      (fun r : ℝ => ∫ t in (0 : ℝ)..θ, -(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2))
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..θ, -log |2 * sin t|)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => (log 5 + log 2) / 2 + |log (|2 * sin t|)|) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun r => Measurable.aestronglyMeasurable ?_
      exact (Real.measurable_log.comp (by fun_prop)).const_mul _
    · filter_upwards [hIoo] with r hr
      filter_upwards [ae_sin_ne_zero] with t ht _
      have h := abs_log_one_sub_two_mul_cos_add_sq_le hr.1.le hr.2.le ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    · exact intervalIntegrable_const.add (intervalIntegrable_log_abs_two_mul_sin 0 θ).abs
    · filter_upwards [ae_sin_ne_zero] with t ht _
      have h1 : (1 : ℝ) - 2 * 1 * cos (2 * t) + 1 ^ 2 = |2 * sin t| ^ 2 := by
        rw [one_sub_two_mul_cos_add_sq, sq_abs]
        ring
      have hne : (1 : ℝ) - 2 * 1 * cos (2 * t) + 1 ^ 2 ≠ 0 := by
        rw [h1]
        exact pow_ne_zero 2 (abs_ne_zero.2 (mul_ne_zero two_ne_zero ht))
      have hg : ContinuousAt (fun r : ℝ => 1 - 2 * r * cos (2 * t) + r ^ 2) 1 := by fun_prop
      have hc : ContinuousAt (fun r : ℝ => -(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2)) 1 :=
        continuousAt_const.mul (hg.log hne)
      have ht' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      have hval : -(1 / 2) * log (1 - 2 * 1 * cos (2 * t) + 1 ^ 2) = -log |2 * sin t| := by
        rw [h1, Real.log_pow]
        push_cast
        ring
      rwa [hval] at ht'
  have heq : (fun r : ℝ => ∑' n : ℕ, r ^ n * sin (2 * n * θ) / (2 * n ^ 2)) =ᶠ[𝓝[<] 1]
      fun r : ℝ => ∫ t in (0 : ℝ)..θ, -(1 / 2) * log (1 - 2 * r * cos (2 * t) + r ^ 2) := by
    filter_upwards [hIoo] with r hr
    exact (hasSum_pow_mul_sin_div (by linarith [hr.1]) hr.2 θ).tsum_eq
  have hlim := tendsto_nhds_unique (hL.congr' heq) hR
  rw [hsummable.hasSum_iff, hlim, lobachevsky, intervalIntegral.integral_neg]

/-- The Lobachevsky function is half the sum of the series `∑ sin (2nθ) / n²`. -/
theorem lobachevsky_eq_tsum (θ : ℝ) :
    lobachevsky θ = 1 / 2 * ∑' n : ℕ, sin (2 * n * θ) / (n : ℝ) ^ 2 := by
  rw [← tsum_mul_left, ← (hasSum_lobachevsky θ).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [div_mul_eq_div_div_swap, one_div_mul_eq_div]

end Fourier

end Hyperbolic


end

section

/-
Numerical bounds for the Lobachevsky function.
-/

/-!
# Numerical bounds for the Lobachevsky function

For `0 < θ ≤ 1` the Lobachevsky function has the expansion
`Λ(θ) = θ - θ log (2θ) + θ³/18 + θ⁵/900 + ⋯`, obtained by integrating the Taylor expansion of
`log (sin t / t)`.  With a Taylor bound of order seven for the sine this gives two-sided
polynomial bounds for `Λ`, and with `Λ(π/3) = (2/3) Λ(π/6)` the value
`Λ(π/3) = 0.338313…`, so that `3 Λ(π/3) = 1.01494…` and `6 Λ(π/3) = 2.02988…`.

## Main results

* `Hyperbolic.abs_sin_sub_le`: `|sin x - (x - x³/6 + x⁵/120)| ≤ |x|⁷ / 4410` for `|x| ≤ 1`.
* `Hyperbolic.log_sin_div_bounds`: bounds for `log (sin t / t)` on `(0, 1]`.
* `Hyperbolic.lobachevsky_bounds`: bounds for `Λ(θ)` on `(0, 1]`.
* `Hyperbolic.lobachevsky_pi_div_three_bounds`: `0.33831 < Λ(π/3) < 0.33832`.
-/

namespace Hyperbolic

open Real MeasureTheory intervalIntegral

/-- A Taylor bound of order seven for the complex sine on the unit disc. -/
theorem norm_sin_sub_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)‖ ≤ ‖x‖ ^ 7 / 4410 :=
  calc
    ‖Complex.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)‖ =
        ‖(Complex.exp (-x * Complex.I) -
            ∑ m ∈ Finset.range 7, (-x * Complex.I) ^ m / m.factorial) * Complex.I / 2 -
          (Complex.exp (x * Complex.I) -
            ∑ m ∈ Finset.range 7, (x * Complex.I) ^ m / m.factorial) * Complex.I / 2‖ := by
      simp [Complex.sin, field, Finset.sum_range_succ, Nat.factorial]
      grind [Complex.I_sq, two_ne_zero]
    _ ≤ ‖Complex.exp (-x * Complex.I) -
            ∑ m ∈ Finset.range 7, (-x * Complex.I) ^ m / m.factorial‖ / 2 +
          ‖Complex.exp (x * Complex.I) -
            ∑ m ∈ Finset.range 7, (x * Complex.I) ^ m / m.factorial‖ / 2 := by
      grw [norm_sub_le]
      simp
    _ ≤ ‖-x * Complex.I‖ ^ 7 * (Nat.succ 7 * (Nat.factorial 7 * (7 : ℕ) : ℝ)⁻¹) / 2 +
          ‖x * Complex.I‖ ^ 7 * (Nat.succ 7 * (Nat.factorial 7 * (7 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [Complex.exp_bound (by simpa) (by simp), Complex.exp_bound (by simpa) (by simp)]
    _ = ‖x‖ ^ 7 / 4410 := by
      norm_num [mul_one_div, Nat.factorial]

/-- A Taylor bound of order seven for the real sine on `[-1, 1]`. -/
theorem abs_sin_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 4410 := by
  have h := norm_sin_sub_le (x := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have e : Complex.sin x - ((x : ℂ) - (x : ℂ) ^ 3 / 6 + (x : ℂ) ^ 5 / 120) =
      ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- For `0 ≤ u ≤ 1/4`: `u + u²/2 ≤ -log (1 - u) ≤ u + u²/2 + u³ / (1 - u)`. -/
theorem neg_log_one_sub_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    u + u ^ 2 / 2 ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + u ^ 2 / 2 + u ^ 3 / (1 - u) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h3 := Real.abs_log_sub_add_sum_range_le habs 3
  have h2 := Real.abs_log_sub_add_sum_range_le habs 2
  rw [abs_of_nonneg h0] at h2 h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2 h3
  norm_num at h2 h3
  have hpos : 0 < 1 - u := by linarith
  have h4 : u ^ 4 / (1 - u) ≤ u ^ 3 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith
  constructor
  · have := (abs_le.mp h3).2
    linarith
  · have := (abs_le.mp h2).1
    linarith

/-- A polynomial inequality used to bound `log (sin t / t)` from above. -/
theorem taylorPoly_lower {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s / 6 + s ^ 2 / 180 - s ^ 3 / 600 ≤
      (s / 6 - s ^ 2 / 120 - s ^ 3 / 4410) + (s / 6 - s ^ 2 / 120 - s ^ 3 / 4410) ^ 2 / 2 := by
  have e3 : 0 ≤ s ^ 3 := by positivity
  have e4 : 0 ≤ s ^ 3 * (1 - s) := mul_nonneg e3 (by linarith)
  have e5 : 0 ≤ s ^ 5 := by positivity
  have e6 : 0 ≤ s ^ 6 := by positivity
  nlinarith

/-- A polynomial inequality used to bound `log (sin t / t)` from below. -/
theorem taylorPoly_upper {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (s / 6 - s ^ 2 / 120 + s ^ 3 / 4410) + (s / 6 - s ^ 2 / 120 + s ^ 3 / 4410) ^ 2 / 2 ≤
      s / 6 + s ^ 2 / 180 := by
  have e3 : 0 ≤ s ^ 3 := by positivity
  have e4 : 0 ≤ s ^ 3 * (1 - s) := mul_nonneg e3 (by linarith)
  have e5 : 0 ≤ s ^ 5 := by positivity
  have e6 : 0 ≤ s ^ 5 * (1 - s) := mul_nonneg e5 (by linarith)
  have e7 : 0 ≤ s ^ 4 * (1 - s) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- For `0 < t ≤ 1`, the logarithm of `sin t / t` lies between `-(t²/6 + t⁴/180 + t⁶/180)` and
`-(t²/6 + t⁴/180 - t⁶/600)`; its Taylor expansion is `-(t²/6 + t⁴/180 + t⁶/2835 + ⋯)`. -/
theorem log_sin_div_bounds {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    -(t ^ 2 / 6 + t ^ 4 / 180 + t ^ 6 / 180) ≤ Real.log (Real.sin t / t) ∧
      Real.log (Real.sin t / t) ≤ -(t ^ 2 / 6 + t ^ 4 / 180 - t ^ 6 / 600) := by
  have hs := abs_sin_sub_le (x := t) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hs
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have e4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
  have e6 : (t ^ 2) ^ 3 = t ^ 6 := by ring
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht2' : 0 ≤ t ^ 2 := by positivity
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have ht6 : 0 ≤ t ^ 6 := by positivity
  have ht46 : t ^ 6 ≤ t ^ 4 := by
    have : t ^ 6 = t ^ 4 * t ^ 2 := by ring
    nlinarith
  have ht24 : t ^ 4 ≤ t ^ 2 := by
    have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - Real.sin t / t := ⟨_, rfl⟩
  have hsin : Real.sin t / t = 1 - u := by rw [hu]; ring
  have hu_lo : t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410 ≤ u := by
    have h : Real.sin t / t ≤ 1 - (t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410) := by
      rw [div_le_iff₀ h0]
      have e : (1 - (t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410)) * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 4410 := by ring
      rw [e]
      linarith
    linarith
  have hu_hi : u ≤ t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410 := by
    have h : 1 - (t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410) ≤ Real.sin t / t := by
      rw [le_div_iff₀ h0]
      have e : (1 - (t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410)) * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 4410 := by ring
      rw [e]
      linarith
    linarith
  have hw0 : 0 ≤ t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410 := by linarith
  have hW : t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410 ≤ t ^ 2 / 6 := by linarith
  have hu0 : 0 ≤ u := le_trans hw0 hu_lo
  have hu6 : u ≤ t ^ 2 / 6 := le_trans hu_hi hW
  obtain ⟨hl1, hl2⟩ := neg_log_one_sub_bounds hu0 (by linarith)
  rw [hsin]
  constructor
  · have hA : u + u ^ 2 / 2 ≤ (t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410) +
        (t ^ 2 / 6 - t ^ 4 / 120 + t ^ 6 / 4410) ^ 2 / 2 := by
      nlinarith
    have hB := taylorPoly_upper ht2' ht2
    rw [e4, e6] at hB
    have hC : u ^ 3 / (1 - u) ≤ t ^ 6 / 180 := by
      rw [div_le_iff₀ (by linarith)]
      have hu3 : u ^ 3 ≤ (t ^ 2 / 6) ^ 3 := pow_le_pow_left₀ hu0 hu6 3
      have e : (t ^ 2 / 6) ^ 3 = t ^ 6 / 216 := by ring
      rw [e] at hu3
      nlinarith
    linarith
  · have hA : (t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410) +
        (t ^ 2 / 6 - t ^ 4 / 120 - t ^ 6 / 4410) ^ 2 / 2 ≤ u + u ^ 2 / 2 := by
      nlinarith
    have hB := taylorPoly_lower ht2' ht2
    rw [e4, e6] at hB
    linarith


/-- The integral over `[0, θ]` of `log 2 + log t` minus an even polynomial of degree six. -/
theorem integral_log_sub_poly (θ c : ℝ) :
    IntervalIntegrable (fun t : ℝ => log 2 + log t - (t ^ 2 / 6 + t ^ 4 / 180 + c * t ^ 6))
        volume 0 θ ∧
      ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + t ^ 4 / 180 + c * t ^ 6)) =
        θ * log 2 + (θ * log θ - θ) - (θ ^ 3 / 18 + θ ^ 5 / 900 + c * θ ^ 7 / 7) := by
  have hp : Continuous fun t : ℝ => t ^ 2 / 6 + t ^ 4 / 180 + c * t ^ 6 := by fun_prop
  have hi1 : IntervalIntegrable (fun t : ℝ => log 2 + log t) volume 0 θ :=
    intervalIntegrable_const.add intervalIntegrable_log'
  have hpoly : ∫ t in (0 : ℝ)..θ, (t ^ 2 / 6 + t ^ 4 / 180 + c * t ^ 6) =
      θ ^ 3 / 18 + θ ^ 5 / 900 + c * θ ^ 7 / 7 := by
    have h2 : Continuous fun t : ℝ => t ^ 2 / 6 := by fun_prop
    have h4 : Continuous fun t : ℝ => t ^ 4 / 180 := by fun_prop
    have h6 : Continuous fun t : ℝ => c * t ^ 6 := by fun_prop
    have i2 : IntervalIntegrable (fun t : ℝ => t ^ 2 / 6) volume 0 θ := h2.intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun t : ℝ => t ^ 4 / 180) volume 0 θ :=
      h4.intervalIntegrable _ _
    have i6 : IntervalIntegrable (fun t : ℝ => c * t ^ 6) volume 0 θ := h6.intervalIntegrable _ _
    have i24 : IntervalIntegrable (fun t : ℝ => t ^ 2 / 6 + t ^ 4 / 180) volume 0 θ := i2.add i4
    rw [intervalIntegral.integral_add i24 i6, intervalIntegral.integral_add i2 i4,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
    ring
  refine ⟨hi1.sub (hp.intervalIntegrable _ _), ?_⟩
  rw [intervalIntegral.integral_sub hi1 (hp.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, hpoly]
  simp

/-- Bounds for the Lobachevsky function on `(0, 1]` from the Taylor expansion
`Λ(θ) = θ - θ log (2θ) + θ³/18 + θ⁵/900 + ⋯`. -/
theorem lobachevsky_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    θ - θ * log (2 * θ) + θ ^ 3 / 18 + θ ^ 5 / 900 - θ ^ 7 / 4200 ≤ lobachevsky θ ∧
      lobachevsky θ ≤ θ - θ * log (2 * θ) + θ ^ 3 / 18 + θ ^ 5 / 900 + θ ^ 7 / 1260 := by
  have hlog : log (2 * θ) = log 2 + log θ := log_mul two_ne_zero h0.ne'
  have hpt : ∀ t ∈ Set.Ioo 0 θ,
      log |2 * sin t| = log 2 + log t + log (sin t / t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2, pi_gt_three])
    have e : 2 * sin t = 2 * t * (sin t / t) := by field_simp
    rw [abs_of_pos (by positivity), e, log_mul (by positivity) (by positivity),
      log_mul two_ne_zero ht0.ne']
  obtain ⟨i1, e1⟩ := integral_log_sub_poly θ (-(1 / 600))
  obtain ⟨i2, e2⟩ := integral_log_sub_poly θ (1 / 180)
  have hint := intervalIntegrable_log_abs_two_mul_sin 0 θ
  constructor
  · have hle : ∫ t in (0 : ℝ)..θ, log |2 * sin t| ≤
        ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + t ^ 4 / 180 + -(1 / 600) * t ^ 6)) := by
      refine integral_mono_on_of_le_Ioo h0.le hint i1 fun t ht => ?_
      rw [hpt t ht]
      have := (log_sin_div_bounds ht.1 (by linarith [ht.2])).2
      linarith
    rw [e1] at hle
    rw [lobachevsky, hlog]
    linarith
  · have hle : ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + t ^ 4 / 180 + 1 / 180 * t ^ 6)) ≤
        ∫ t in (0 : ℝ)..θ, log |2 * sin t| := by
      refine integral_mono_on_of_le_Ioo h0.le i2 hint fun t ht => ?_
      rw [hpt t ht]
      have := (log_sin_div_bounds ht.1 (by linarith [ht.2])).1
      linarith
    rw [e2] at hle
    rw [lobachevsky, hlog]
    linarith

/-- Bounds for `log (1 + x)` with `0 ≤ x < 1` from its Taylor polynomial of degree four. -/
theorem log_one_add_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 - x ^ 5 / (1 - x) ≤ log (1 + x) ∧
      log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / (1 - x) := by
  have habs : |-x| < 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le habs 4
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  obtain ⟨h2, h3⟩ := abs_le.mp h
  constructor
  · linarith
  · linarith

/-- **Numerical value of `Λ(π/3)`**: `0.33831 < Λ(π/3) < 0.33832`. -/
theorem lobachevsky_pi_div_three_bounds :
    0.33831 < lobachevsky (π / 3) ∧ lobachevsky (π / 3) < 0.33832 := by
  have ha : (3141592 / 6000000 : ℝ) < π / 6 := by
    have := pi_gt_d6
    linarith
  have hb : π / 6 < (3141593 / 6000000 : ℝ) := by
    have := pi_lt_d6
    linarith
  have h0 : (0 : ℝ) < π / 6 := by positivity
  obtain ⟨hlo, hhi⟩ := lobachevsky_bounds h0 (by linarith)
  have e2 : 2 * (π / 6) = π / 3 := by ring
  rw [e2] at hlo hhi
  -- bounds for `log (π / 3)`
  have hxl : (1 : ℝ) + 141592 / 3000000 < π / 3 := by
    have := pi_gt_d6
    linarith
  have hxh : π / 3 < (1 : ℝ) + 141593 / 3000000 := by
    have := pi_lt_d6
    linarith
  have hL1 : log (1 + 141592 / 3000000) ≤ log (π / 3) :=
    log_le_log (by norm_num) hxl.le
  have hL2 : log (π / 3) ≤ log (1 + 141593 / 3000000) :=
    log_le_log (by positivity) hxh.le
  have hU := (log_one_add_bounds (x := 141593 / 3000000) (by norm_num) (by norm_num)).2
  have hL := (log_one_add_bounds (x := 141592 / 3000000) (by norm_num) (by norm_num)).1
  have hUn : log (π / 3) ≤ 4611791 / 100000000 := by
    refine le_trans hL2 (le_trans hU ?_)
    norm_num
  have hLn : (4611709 / 100000000 : ℝ) ≤ log (π / 3) := by
    refine le_trans ?_ (le_trans hL hL1)
    norm_num
  -- powers of `π / 6`
  have hpa : ∀ n : ℕ, (3141592 / 6000000 : ℝ) ^ n ≤ (π / 6) ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) ha.le n
  have hpb : ∀ n : ℕ, (π / 6) ^ n ≤ (3141593 / 6000000 : ℝ) ^ n := fun n =>
    pow_le_pow_left₀ h0.le hb.le n
  have h3 := lobachevsky_pi_div_six
  constructor
  · have hm : (3141592 / 6000000 : ℝ) * (1 - 4611791 / 100000000) ≤
        π / 6 * (1 - log (π / 3)) :=
      mul_le_mul ha.le (by linarith) (by norm_num) h0.le
    have k3 := hpa 3
    have k5 := hpa 5
    have k7 := hpb 7
    have hnum : (0.33831 : ℝ) * (3 / 2) < (3141592 / 6000000 : ℝ) * (1 - 4611791 / 100000000) +
        (3141592 / 6000000 : ℝ) ^ 3 / 18 + (3141592 / 6000000 : ℝ) ^ 5 / 900 -
        (3141593 / 6000000 : ℝ) ^ 7 / 4200 := by
      norm_num
    linarith
  · have hm : π / 6 * (1 - log (π / 3)) ≤
        (3141593 / 6000000 : ℝ) * (1 - 4611709 / 100000000) :=
      mul_le_mul hb.le (by linarith) (by linarith) (by norm_num)
    have k3 := hpb 3
    have k5 := hpb 5
    have k7 := hpb 7
    have hnum : (3141593 / 6000000 : ℝ) * (1 - 4611709 / 100000000) +
        (3141593 / 6000000 : ℝ) ^ 3 / 18 + (3141593 / 6000000 : ℝ) ^ 5 / 900 +
        (3141593 / 6000000 : ℝ) ^ 7 / 1260 < (0.33832 : ℝ) * (3 / 2) := by
      norm_num
    linarith


/-- The volume `3 Λ(π/3)` of the regular ideal tetrahedron lies between `1.01493` and
`1.01496`. -/
theorem three_mul_lobachevsky_pi_div_three_bounds :
    1.01493 < 3 * lobachevsky (π / 3) ∧ 3 * lobachevsky (π / 3) < 1.01496 := by
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_three_bounds
  constructor
  · linarith
  · linarith

/-- The volume `6 Λ(π/3)` of the complement of the figure-eight knot lies between `2.02986` and
`2.02992`. -/
theorem six_mul_lobachevsky_pi_div_three_bounds :
    2.02986 < 6 * lobachevsky (π / 3) ∧ 6 * lobachevsky (π / 3) < 2.02992 := by
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_three_bounds
  constructor
  · linarith
  · linarith

end Hyperbolic


end
