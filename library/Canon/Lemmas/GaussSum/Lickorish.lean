/-
The Kirby colour at `A = exp(π i / r)` for odd `r`: Chebyshev values, Lickorish's constants and the
surgery formula for one component.
-/
import Canon.Lemmas.GaussSum.KirbyValue
import Canon.Lemmas.WRT.ChebyshevSum

/-!
# Lickorish's constants at `A = exp(π i / r)`, `r` odd

In the skein-theoretic construction of the 3-manifold invariants, a component of a surgery link
is coloured by the Kirby colour `ω = ∑_{n ≤ r-2} ⟨e_n⟩ e_n`, where `e_n` is the `n`-th Chebyshev
polynomial `S_n` and `⟨e_n⟩ = S_n(-A² - A⁻²)` is its value on the unknot.  A full twist multiplies
`e_n` by `t_n = (-1)^n A^(n(n+2))`.  This file evaluates, at `A = exp(π i / r)` with `r ≥ 3` odd
and `μ = sin(2π/r) / √r`, everything that the surgery formula for a knot needs.

## Main results

* `GaussBinomial.eval_chebyshevS_eq_sin`: `⟨e_n⟩ = (-1)^n sin(2(n+1)π/r) / sin(2π/r)`.
* `GaussBinomial.mu_mul_sum`: `μ ∑ ⟨e_n⟩² = √r / (2 sin(2π/r))`.
* `GaussBinomial.mu_mul_sum_inv_twist`: `μ ∑ ⟨e_n⟩² t_n⁻¹ = exp((3/r + (r+1)/4) π i)`.
* `GaussBinomial.mu_mul_sum_twist`: `μ ∑ ⟨e_n⟩² t_n = exp(-(3/r + (r+1)/4) π i)`.
* `GaussBinomial.lickorish_knot_sum`: the product of the three factors of the surgery formula for
  a knot with framing `p`.
-/

namespace GaussBinomial

open Finset Complex Real Polynomial

/-- The Chebyshev polynomial `S_n` at the loop value `-a² - b²`, where `a b = 1`:
`(a² - b²) · S_n(-a² - b²) = (-1)^n (a^(2(n+1)) - b^(2(n+1)))`. -/
theorem sq_sub_sq_mul_eval_chebyshevS {R : Type*} [CommRing R] {a b : R} (hab : a * b = 1)
    (n : ℕ) :
    (a ^ 2 - b ^ 2) * (Chebyshev.S R (n : ℤ)).eval (-a ^ 2 - b ^ 2)
      = (-1) ^ n * (a ^ (2 * (n + 1)) - b ^ (2 * (n + 1))) := by
  have h : -a ^ 2 * -b ^ 2 = 1 := by rw [neg_mul_neg, ← mul_pow, hab, one_pow]
  have h1 := WRT.eval_S_mul_sub h n
  have e1 : (-a ^ 2) ^ (n + 1) = (-1) ^ (n + 1) * a ^ (2 * (n + 1)) := by
    rw [neg_pow, ← pow_mul]
  have e2 : (-b ^ 2) ^ (n + 1) = (-1) ^ (n + 1) * b ^ (2 * (n + 1)) := by
    rw [neg_pow, ← pow_mul]
  rw [e1, e2] at h1
  rw [sub_eq_add_neg (-a ^ 2) (b ^ 2)]
  linear_combination -h1

/-- The value of the Chebyshev polynomial `S_n` at `-A² - A⁻²` for `A = exp(π i / (2N+1))`,
`N ≥ 1`: it is `(-1)^n sin(2(n+1)π/(2N+1)) / sin(2π/(2N+1))`. -/
theorem eval_chebyshevS_exp_pi_div {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)
      = (-1) ^ n * ((cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * (n + 1))
            - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * (n + 1)))
          / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)) := by
  set A : ℂ := cexp (π * I / (2 * N + 1 : ℕ)) with hAdef
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hsin := sin_two_pi_div_pos hN
  have hd : A ^ 2 - A⁻¹ ^ 2 ≠ 0 := by
    rw [hAdef, exp_pi_div_sq_sub_inv_sq N]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin.ne')
  have h := sq_sub_sq_mul_eval_chebyshevS (mul_inv_cancel₀ hA0) n
  rw [← mul_div_assoc, eq_div_iff hd, mul_comm]
  exact h

/-- `A^(2k) - A^(-2k) = 2 i sin(2kπ/(2N+1))` for `A = exp(π i / (2N+1))`. -/
theorem exp_pi_div_pow_sub_inv_pow (N k : ℕ) :
    cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * k) - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * k)
      = 2 * I * Real.sin (2 * k * π / (2 * N + 1)) := by
  have h1 : cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * k)
      = cexp (((2 * k * π / (2 * N + 1) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * k)
      = cexp (-((2 * k * π / (2 * N + 1) : ℝ) : ℂ) * I) := by
    rw [inv_pow, h1, ← Complex.exp_neg]; congr 1; ring
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  linear_combination (cexp (((2 * k * π / (2 * N + 1) : ℝ) : ℂ) * I)
    - cexp (-((2 * k * π / (2 * N + 1) : ℝ) : ℂ) * I)) * Complex.I_mul_I

/-- The quantum integer `(A^(2k) - A^(-2k)) / (A² - A⁻²)` at `A = exp(π i / (2N+1))`, `N ≥ 1`, is
`sin(2kπ/(2N+1)) / sin(2π/(2N+1))`. -/
theorem exp_pi_div_pow_sub_inv_pow_div {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * k) - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * k))
        / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)
      = (Real.sin (2 * k * π / (2 * N + 1)) / Real.sin (2 * π / (2 * N + 1)) : ℝ) := by
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  rw [exp_pi_div_pow_sub_inv_pow, exp_pi_div_sq_sub_inv_sq, Complex.ofReal_div]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

/-- The value of the Chebyshev polynomial `S_n` at `-A² - A⁻²` for `A = exp(π i / (2N+1))`,
`N ≥ 1`, in real form: `(-1)^n sin(2(n+1)π/(2N+1)) / sin(2π/(2N+1))`. -/
theorem eval_chebyshevS_exp_pi_div_eq_sin {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)
      = (-1) ^ n
        * (Real.sin (2 * (n + 1) * π / (2 * N + 1)) / Real.sin (2 * π / (2 * N + 1)) : ℝ) := by
  rw [eval_chebyshevS_exp_pi_div hN, exp_pi_div_pow_sub_inv_pow_div hN]
  push_cast
  ring

/-- The square of the value of `S_n` at `-A² - A⁻²` for `A = exp(π i / (2N+1))`, `N ≥ 1`. -/
theorem eval_chebyshevS_exp_pi_div_sq {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2
      = ((cexp (π * I / (2 * N + 1 : ℕ)) ^ (2 * (n + 1))
            - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ (2 * (n + 1)))
          / (cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2)) ^ 2 := by
  rw [eval_chebyshevS_exp_pi_div hN, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- The Kirby-colour sum `∑_{n<2N} ⟨e_n⟩²` at `A = exp(π i / (2N+1))`, `N ≥ 1`, where
`⟨e_n⟩ = S_n(-A² - A⁻²)`: it equals `(2N+1) / (2 sin²(2π/(2N+1)))`. -/
theorem sum_eval_chebyshevS_sq {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N), (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2
      = (2 * N + 1) / (2 * (Real.sin (2 * π / (2 * N + 1)) : ℂ) ^ 2) := by
  rw [← sum_delta_sq hN]
  exact sum_congr rfl fun n _ => eval_chebyshevS_exp_pi_div_sq hN n

/-- The Kirby-colour sum against the inverse twists at `A = exp(π i / (2N+1))`, `N ≥ 1`:
`∑_{n<2N} ⟨e_n⟩² t_n⁻¹ = √(2N+1) · i^(N+1) · A³ / sin(2π/(2N+1))`, where
`⟨e_n⟩ = S_n(-A² - A⁻²)` and `t_n = (-1)^n A^(n(n+2))`. -/
theorem sum_eval_chebyshevS_sq_mul_inv_twist {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N), (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2
        * ((-1) ^ n * cexp (π * I / (2 * N + 1 : ℕ)) ^ (n * (n + 2)))⁻¹
      = Real.sqrt (2 * N + 1) * I ^ (N + 1) * cexp (π * I / (2 * N + 1 : ℕ)) ^ 3
        / Real.sin (2 * π / (2 * N + 1)) := by
  rw [← sum_delta_sq_mul_inv_twist hN]
  exact sum_congr rfl fun n _ => by rw [eval_chebyshevS_exp_pi_div_sq hN n]

/-- The Kirby-colour sum against the twists at `A = exp(π i / (2N+1))`, `N ≥ 1`:
`∑_{n<2N} ⟨e_n⟩² t_n = √(2N+1) · (-i)^(N+1) · A⁻³ / sin(2π/(2N+1))`. -/
theorem sum_eval_chebyshevS_sq_mul_twist {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (2 * N), (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2
        * ((-1) ^ n * cexp (π * I / (2 * N + 1 : ℕ)) ^ (n * (n + 2)))
      = Real.sqrt (2 * N + 1) * (-I) ^ (N + 1) * (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 3
        / Real.sin (2 * π / (2 * N + 1)) := by
  rw [← sum_delta_sq_mul_twist hN]
  exact sum_congr rfl fun n _ => by rw [eval_chebyshevS_exp_pi_div_sq hN n]

/-- The `p`-th power of the twist factor `t_n = (-1)^n A^(n(n+2))` of the colour `e_n` is
`(-A)^(p(n²+2n))`. -/
theorem twist_zpow {K : Type*} [Field K] (A : K) (n : ℕ) (p : ℤ) :
    ((-1) ^ n * A ^ (n * (n + 2))) ^ p = (-A) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) := by
  rw [← neg_one_pow_mul_add_two (K := K) n, ← neg_pow, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- Lickorish's constant `⟨μω⟩_{U₋}` at `A = exp(π i / r)`, `r ≥ 3` odd, with
`μ = sin(2π/r) / √r`: the Kirby colour on the unknot with framing `-1` has the value
`exp((3/r + (r+1)/4) π i)`. -/
theorem mu_mul_sum_inv_twist {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
            (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ^ 2
          * ((-1) ^ n * cexp (π * I / r) ^ (n * (n + 2)))⁻¹
      = cexp ((3 / r + (r + 1) / 4) * π * I) := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hsq : (0 : ℝ) < Real.sqrt (2 * N + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqC : (Real.sqrt (2 * N + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
  rw [Nat.add_sub_cancel, sum_eval_chebyshevS_sq_mul_inv_twist hN, hcast,
    ← I_pow_mul_exp_pi_div_cube N, Complex.ofReal_div]
  field_simp

/-- Lickorish's constant `⟨μω⟩_{U₊}` at `A = exp(π i / r)`, `r ≥ 3` odd, with
`μ = sin(2π/r) / √r`: the Kirby colour on the unknot with framing `+1` has the value
`exp(-(3/r + (r+1)/4) π i)`. -/
theorem mu_mul_sum_twist {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
            (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ^ 2
          * ((-1) ^ n * cexp (π * I / r) ^ (n * (n + 2)))
      = cexp (-((3 / r + (r + 1) / 4) * π * I)) := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hsq : (0 : ℝ) < Real.sqrt (2 * N + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqC : (Real.sqrt (2 * N + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
  have hA0 : cexp (π * I / (2 * N + 1 : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  have hI : (-I) ^ (N + 1) * (cexp (π * I / (2 * N + 1 : ℕ)))⁻¹ ^ 3
      = (I ^ (N + 1) * cexp (π * I / (2 * N + 1 : ℕ)) ^ 3)⁻¹ := by
    rw [mul_inv, ← inv_pow, ← inv_pow, Complex.inv_I]
  rw [Nat.add_sub_cancel, sum_eval_chebyshevS_sq_mul_twist hN, hcast, Complex.exp_neg,
    ← I_pow_mul_exp_pi_div_cube N, ← hI, Complex.ofReal_div]
  field_simp

/-- Lickorish's constant `⟨μω⟩_U` at `A = exp(π i / r)`, `r ≥ 3` odd, with `μ = sin(2π/r) / √r`:
the Kirby colour on the unknot with framing `0` has the value `√r / (2 sin(2π/r))`. -/
theorem mu_mul_sum {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
            (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ^ 2
      = ((Real.sqrt r / (2 * Real.sin (2 * π / r)) : ℝ) : ℂ) := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  have hsin := sin_two_pi_div_pos hN
  have hsinC : (Real.sin (2 * π / (2 * N + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
  have hsq : (0 : ℝ) < Real.sqrt (2 * N + 1) := Real.sqrt_pos.mpr hpos
  have hsqC : (Real.sqrt (2 * N + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
  have hsq2 : (Real.sqrt (2 * N + 1) : ℂ) ^ 2 = 2 * N + 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]; push_cast; ring
  rw [Nat.add_sub_cancel, sum_eval_chebyshevS_sq hN, hcast, Complex.ofReal_div,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  linear_combination -hsq2

/-- The value `⟨e_n⟩ = S_n(-A² - A⁻²)` of the unknot coloured by `e_n`, at `A = exp(π i / r)` with
`r ≥ 3` odd: it is `(-1)^n sin(2(n+1)π/r) / sin(2π/r)`. -/
theorem eval_chebyshevS_eq_sin {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (n : ℕ) :
    (Chebyshev.S ℂ (n : ℤ)).eval (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2)
      = (-1) ^ n * ((Real.sin (2 * (n + 1) * π / r) / Real.sin (2 * π / r) : ℝ) : ℂ) := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
  rw [eval_chebyshevS_exp_pi_div_eq_sin hN, hcast]

/-- The value `⟨e_n⟩ = S_n(-A² - A⁻²)` does not vanish for `n ≤ r - 2`, at `A = exp(π i / r)` with
`r ≥ 3` odd. -/
theorem eval_chebyshevS_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) {n : ℕ} (hn : n < r - 1) :
    (Chebyshev.S ℂ (n : ℤ)).eval (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ≠ 0 := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  set A : ℂ := cexp (π * I / (2 * N + 1 : ℕ)) with hAdef
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hζ : IsPrimitiveRoot (A ^ 2) (2 * N + 1) := isPrimitiveRoot_exp_pi_div_sq N
  have hsin := sin_two_pi_div_pos hN
  have hd : A ^ 2 - A⁻¹ ^ 2 ≠ 0 := by
    rw [hAdef, exp_pi_div_sq_sub_inv_sq N]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin.ne')
  rw [eval_chebyshevS_exp_pi_div hN]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (div_ne_zero ?_ hd)
  intro h
  have h1 : (A ^ 2) ^ (2 * (n + 1)) = 1 := by
    have h2 : A ^ (2 * (n + 1)) = A⁻¹ ^ (2 * (n + 1)) := sub_eq_zero.mp h
    have h3' : A ^ (2 * (n + 1)) * A ^ (2 * (n + 1)) = 1 := by
      nth_rewrite 2 [h2]
      rw [← mul_pow, mul_inv_cancel₀ hA0, one_pow]
    rw [← pow_mul, ← h3', ← pow_add]
    congr 1
    ring
  have hdvd : 2 * N + 1 ∣ 2 * (n + 1) := (hζ.pow_eq_one_iff_dvd _).mp h1
  have hcop : Nat.Coprime (2 * N + 1) 2 := (Nat.coprime_two_left.mpr ⟨N, rfl⟩).symm
  have hdvd' : 2 * N + 1 ∣ n + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd (Nat.succ_pos n) hdvd'
  omega

/-- Lickorish's surgery formula for one component, evaluated at `A = exp(π i / r)` with `r ≥ 3`
odd.  Write `⟨e_n⟩ = S_n(-A² - A⁻²)`, `t_n = (-1)^n A^(n(n+2))` and `μ = sin(2π/r) / √r`, and let
the component have framing `p` and coloured values `⟨e_n⟩ J_n` after the framing is taken out.
Then `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^(sign p) μ ∑_n ⟨e_n⟩ t_n^p ⟨e_n⟩ J_n` equals
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_n sin²(2(n+1)π/r) (-A)^(p(n²+2n)) J_n`, the sums over
`0 ≤ n ≤ r - 2`. -/
theorem lickorish_knot_sum {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (p : ℤ) (J : ℕ → ℂ) :
    (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
              (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ^ 2)⁻¹
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
              (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) ^ 2
            * ((-1) ^ n * cexp (π * I / r) ^ (n * (n + 2)))⁻¹) ^ Int.sign p
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
              (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2)
            * (((-1) ^ n * cexp (π * I / r) ^ (n * (n + 2))) ^ p
              * ((Chebyshev.S ℂ (n : ℤ)).eval
                  (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) * J n)))
      = 2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I)
        * ∑ n ∈ range (r - 1), (Real.sin (2 * (n + 1) * π / r) : ℂ) ^ 2
            * (-cexp (π * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) * J n := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsin : 0 < Real.sin (2 * π / r) := by
    obtain ⟨N, rfl⟩ := hr
    have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
    rw [hcast]
    exact sin_two_pi_div_pos (by omega)
  have hsinC : (Real.sin (2 * π / r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hsq : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsqC : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hsq2 : (Real.sqrt r : ℂ) ^ 2 = r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr0.le]; simp
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [mu_mul_sum hr h3, mu_mul_sum_inv_twist hr h3, ← Complex.exp_int_mul]
  have hexp : ((Int.sign p : ℤ) : ℂ) * ((3 / r + (r + 1) / 4) * π * I)
      = -(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I := by ring
  rw [hexp]
  have hterm : ∀ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
        (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2)
      * (((-1) ^ n * cexp (π * I / r) ^ (n * (n + 2))) ^ p
        * ((Chebyshev.S ℂ (n : ℤ)).eval
            (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) * J n))
      = ((Real.sin (2 * π / r) : ℂ) ^ 2)⁻¹ * ((Real.sin (2 * (n + 1) * π / r) : ℂ) ^ 2
            * (-cexp (π * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) * J n) := by
    intro n _
    have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [eval_chebyshevS_eq_sin hr h3, twist_zpow, Complex.ofReal_div]
    linear_combination ((Real.sin (2 * (n + 1) * π / r) : ℂ) / (Real.sin (2 * π / r) : ℂ)) ^ 2
      * (-cexp (π * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) * J n * hs
  rw [sum_congr rfl hterm, ← mul_sum, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  generalize ∑ n ∈ range (r - 1), (Real.sin (2 * (n + 1) * π / r) : ℂ) ^ 2
            * (-cexp (π * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) * J n = S
  generalize cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I) = E
  field_simp
  linear_combination (-E * S) * hsq2

end GaussBinomial
