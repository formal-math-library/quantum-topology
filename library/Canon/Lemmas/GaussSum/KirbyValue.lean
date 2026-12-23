import Canon.Lemmas.GaussSum.KirbySum
import Mathlib.Algebra.BigOperators.Field

/-!
# Closed values of the Kirby-colour sums at `A = exp(π i / r)`, `r` odd
-/

namespace GaussBinomial

open Finset Complex Real

/-- `exp(π i / (2N+1))` raised to the power `2N+1` is `-1`. -/
theorem exp_pi_div_pow (N : ℕ) : cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * N + 1) = -1 := by
  have hr : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hr, Complex.exp_pi_mul_I]

/-- The square of `exp(π i / (2N+1))` is `exp(2π i / (2N+1))`. -/
theorem exp_pi_div_sq (N : ℕ) :
    cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 = cexp (2 * π * I / (2 * N + 1 : ℕ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The square of `exp(π i / (2N+1))` is a primitive root of unity of order `2N+1`. -/
theorem isPrimitiveRoot_exp_pi_div_sq (N : ℕ) :
    IsPrimitiveRoot (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2) (2 * N + 1) := by
  rw [exp_pi_div_sq]
  exact Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)

/-- `A² - A⁻² = 2 i sin(2π/(2N+1))` for `A = exp(π i / (2N+1))`. -/
theorem exp_pi_div_sq_sub_inv_sq (N : ℕ) :
    cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2
      = 2 * I * Real.sin (2 * π / (2 * N + 1)) := by
  have h1 : cexp (π * I / (2 * N + 1 : ℕ)) ^ 2
      = cexp (((2 * π / (2 * N + 1) : ℝ) : ℂ) * I) := by
    rw [exp_pi_div_sq]; congr 1; push_cast; ring
  have h2 : (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2
      = cexp (-((2 * π / (2 * N + 1) : ℝ) : ℂ) * I) := by
    rw [inv_pow, h1, ← Complex.exp_neg]; congr 1; ring
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  linear_combination (cexp (((2 * π / (2 * N + 1) : ℝ) : ℂ) * I)
    - cexp (-((2 * π / (2 * N + 1) : ℝ) : ℂ) * I)) * Complex.I_mul_I

/-- `sin(2π/(2N+1)) > 0` for `N ≥ 1`. -/
theorem sin_two_pi_div_pos {N : ℕ} (hN : 0 < N) : 0 < Real.sin (2 * π / (2 * N + 1)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < 2 * N + 1 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ h0]
  nlinarith [Real.pi_pos]


/-- The Kirby-colour sum against the inverse twists at `A = exp(π i / (2N+1))`, `N ≥ 1`:
`∑_{n<2N} Δ_n² t_n⁻¹ = √(2N+1) · i^(N+1) · A³ / sin(2π/(2N+1))`, where
`Δ_n = (A^(2(n+1)) - A^(-2(n+1))) / (A² - A⁻²)` up to sign and `t_n = (-1)^n A^(n(n+2))`. -/
theorem sum_delta_sq_mul_inv_twist {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N),
        ((cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * (n + 1))
            - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * (n + 1)))
          / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)) ^ 2
        * ((-1) ^ n * cexp (π * I / (2 * N + 1 : ℕ)) ^ (n * (n + 2)))⁻¹
      = Real.sqrt (2 * N + 1) * I ^ (N + 1) * cexp (π * I / (2 * N + 1 : ℕ)) ^ 3
        / Real.sin (2 * π / (2 * N + 1)) := by
  set A : ℂ := cexp (π * I / (2 * N + 1 : ℕ)) with hAdef
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hA : A ^ (2 * N + 1) = -1 := exp_pi_div_pow N
  have hζ : IsPrimitiveRoot (A ^ 2) (2 * N + 1) := isPrimitiveRoot_exp_pi_div_sq N
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hd : A ^ 2 - A⁻¹ ^ 2 = 2 * I * Real.sin (2 * π / (2 * N + 1)) := exp_pi_div_sq_sub_inv_sq N
  have hd0 : A ^ 2 - A⁻¹ ^ 2 ≠ 0 := by
    rw [hd]; exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC
  have hmain := sum_sq_sub_mul_inv_twist hA hζ
  have hP : ∏ j ∈ range N, (1 - (A ^ 2) ^ (2 * j + 1))
      = (Real.sqrt (2 * N + 1) : ℂ) * ((-I) ^ N * A ^ (N ^ 2)) := by
    have h := prod_one_sub_exp N
    rw [← exp_pi_div_sq N, ← hAdef] at h
    rw [h, hAdef, ← Complex.exp_nat_mul]
    congr 3
    push_cast
    ring
  rw [hP] at hmain
  have hterm : ∀ n : ℕ, ((A ^ (2 * (n + 1)) - A⁻¹ ^ (2 * (n + 1))) / (A ^ 2 - A⁻¹ ^ 2)) ^ 2
        * ((-1) ^ n * A ^ (n * (n + 2)))⁻¹
      = ((A ^ (2 * (n + 1)) - A⁻¹ ^ (2 * (n + 1))) ^ 2 * ((-1) ^ n * A ^ (n * (n + 2)))⁻¹)
        / (A ^ 2 - A⁻¹ ^ 2) ^ 2 := by
    intro n; rw [div_pow]; ring
  rw [sum_congr rfl fun n _ => hterm n, ← Finset.sum_div, hmain, hd]
  have hpow : A⁻¹ ^ (N ^ 2) * A ^ (N ^ 2) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hA0, one_pow]
  have hI : (-1 : ℂ) ^ N * (-I) ^ N = I ^ N := by rw [← mul_pow]; congr 1; ring
  have hA4 : A * (1 - A ^ 4) = -A ^ 3 * (2 * I * Real.sin (2 * π / (2 * N + 1))) := by
    rw [← hd]
    have : A ^ 3 * A⁻¹ ^ 2 = A := by
      have h2 : A ^ 2 * A⁻¹ ^ 2 = 1 := by rw [← mul_pow, hAi, one_pow]
      linear_combination A * h2
    linear_combination -this
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC))
    hsinC]
  have hI2 : I ^ (N + 1) = I ^ N * I := pow_succ I N
  rw [hI2]
  linear_combination (2 * (Real.sqrt (2 * N + 1) : ℂ) * Real.sin (2 * π / (2 * N + 1))
      * A * (1 - A ^ 4) * (-1) ^ N * (-I) ^ N) * hpow
    + (2 * (Real.sqrt (2 * N + 1) : ℂ) * Real.sin (2 * π / (2 * N + 1)) * A * (1 - A ^ 4)) * hI
    + (2 * (Real.sqrt (2 * N + 1) : ℂ) * Real.sin (2 * π / (2 * N + 1)) * I ^ N) * hA4
    - (4 * (Real.sqrt (2 * N + 1) : ℂ) * I ^ N * A ^ 3 * Real.sin (2 * π / (2 * N + 1)) ^ 2 * I)
      * Complex.I_mul_I


/-- The complex conjugate of `exp(π i / (2N+1))` is its inverse. -/
theorem conj_exp_pi_div (N : ℕ) :
    (starRingEnd ℂ) (cexp (π * I / (2 * N + 1 : ℕ))) = (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- The Kirby-colour sum against the twists at `A = exp(π i / (2N+1))`, `N ≥ 1`:
`∑_{n<2N} Δ_n² t_n = √(2N+1) · (-i)^(N+1) · A⁻³ / sin(2π/(2N+1))`, the complex conjugate of
`sum_delta_sq_mul_inv_twist`. -/
theorem sum_delta_sq_mul_twist {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N),
        ((cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * (n + 1))
            - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * (n + 1)))
          / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)) ^ 2
        * ((-1) ^ n * cexp (π * I / (2 * N + 1 : ℕ)) ^ (n * (n + 2)))
      = Real.sqrt (2 * N + 1) * (-I) ^ (N + 1) * (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 3
        / Real.sin (2 * π / (2 * N + 1)) := by
  have h := congrArg (starRingEnd ℂ) (sum_delta_sq_mul_inv_twist hN)
  have hc := conj_exp_pi_div N
  set A : ℂ := cexp (π * I / (2 * N + 1 : ℕ)) with hAdef
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  rw [map_sum, map_div₀, map_mul, map_mul, map_pow, map_pow, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, hc] at h
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, map_div₀, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, map_inv₀,
    map_inv₀, map_mul, map_pow, map_pow, map_neg, map_one, hc, inv_inv]
  have e1 : ((-1 : ℂ) ^ n * A⁻¹ ^ (n * (n + 2)))⁻¹ = (-1) ^ n * A ^ (n * (n + 2)) := by
    rw [mul_inv, inv_pow, inv_inv]
    congr 1
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, inv_one]
    · rw [hn.neg_one_pow]; norm_num
  have e2 : (A⁻¹ ^ (2 * (n + 1)) - A ^ (2 * (n + 1))) / (A⁻¹ ^ 2 - A ^ 2)
      = (A ^ (2 * (n + 1)) - A⁻¹ ^ (2 * (n + 1))) / (A ^ 2 - A⁻¹ ^ 2) := by
    rw [← neg_sub (A ^ (2 * (n + 1))), ← neg_sub (A ^ 2), neg_div_neg_eq]
  rw [e1, e2]

/-- The untwisted Kirby-colour sum at `A = exp(π i / (2N+1))`, `N ≥ 1`:
`∑_{n<2N} Δ_n² = (2N+1) / (2 sin²(2π/(2N+1)))`. -/
theorem sum_delta_sq {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N),
        ((cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * (n + 1))
            - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * (n + 1)))
          / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)) ^ 2
      = (2 * N + 1) / (2 * (Real.sin (2 * π / (2 * N + 1)) : ℂ) ^ 2) := by
  set A : ℂ := cexp (π * I / (2 * N + 1 : ℕ)) with hAdef
  have hζ : IsPrimitiveRoot (A ^ 2) (2 * N + 1) := isPrimitiveRoot_exp_pi_div_sq N
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hd : A ^ 2 - A⁻¹ ^ 2 = 2 * I * Real.sin (2 * π / (2 * N + 1)) := exp_pi_div_sq_sub_inv_sq N
  have hmain := sum_sq_sub hζ hN
  simp_rw [div_pow]
  rw [← Finset.sum_div, hmain, hd]
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsinC))]
  linear_combination (-(4 * (2 * (N : ℂ) + 1) * (Real.sin (2 * π / (2 * N + 1)) : ℂ) ^ 2))
    * Complex.I_mul_I

/-- The phase of the Kirby-colour Gauss sum as an exponential:
`i^(N+1) · exp(π i/(2N+1))³ = exp((3/r + (r+1)/4) π i)` with `r = 2N+1`. -/
theorem I_pow_mul_exp_pi_div_cube (N : ℕ) :
    I ^ (N + 1) * cexp (π * I / (2 * N + 1 : ℕ)) ^ 3
      = cexp ((3 / (2 * N + 1 : ℕ) + ((2 * N + 1 : ℕ) + 1) / 4) * π * I) := by
  have hr : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hI : I = cexp (π / 2 * I) := Complex.exp_pi_div_two_mul_I.symm
  rw [← Complex.exp_nat_mul _ 3]
  nth_rewrite 1 [hI]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

end GaussBinomial
