import Canon.Lemmas.GaussSum.Chirp

/-!
# The quadratic exponential sums of a torus knot

At the root of unity `exp (2π i / N)` the `N`-coloured Jones polynomial of the torus knot
`T(p, q)` is, up to a factor of modulus `1 / (4 p q N)`, a sum of the Gaussian phases
`exp (-π i n² / (2 p q N))` with weights `n²`, over the integers `n = p q j ∓ p + q` with
`j = -(N - 1), -(N - 3), …, N - 1`.  This file defines these sums.

## Main definitions

* `GaussSum.torusNPlus p q N i`, `GaussSum.torusNMinus p q N i`: the integers `p q j - p + q` and
  `p q j + p + q` with `j = 2 i - (N - 1)`.
* `GaussSum.torusZero p q N`: the sum of the differences of the phases of these integers.
* `GaussSum.torusSum p q N`: the same sum with each phase weighted by the square of its integer.
* `GaussSum.torusDual p q N m`: the weight of the frequency `m` in the finite Fourier transform
  of the two sums.

## Main results

* `GaussSum.norm_torusSum_le`: the bound `‖torusSum p q N‖ ≤ 2 N (p q (N + 1))²`.
-/

noncomputable section

namespace GaussSum

/-- The integer `n₊ = p q (2 i - (N - 1)) - p + q`. -/
def torusNPlus (p q N i : ℕ) : ℤ :=
  (p : ℤ) * q * (2 * (i : ℤ) - ((N : ℤ) - 1)) - p + q

/-- The integer `n₋ = p q (2 i - (N - 1)) + p + q`. -/
def torusNMinus (p q N i : ℕ) : ℤ :=
  (p : ℤ) * q * (2 * (i : ℤ) - ((N : ℤ) - 1)) + p + q

/-- The sum `∑_{i < N} (g(n₊) - g(n₋))` of Gaussian phases `g = chirp (2 p q N)`. -/
def torusZero (p q N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N,
    (chirp (2 * p * q * N) (torusNPlus p q N i) - chirp (2 * p * q * N) (torusNMinus p q N i))

/-- The sum `∑_{i < N} (n₊² g(n₊) - n₋² g(n₋))` of Gaussian phases `g = chirp (2 p q N)` weighted
by squares. -/
def torusSum (p q N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N,
    (((torusNPlus p q N i : ℤ) : ℂ) ^ 2 * chirp (2 * p * q * N) (torusNPlus p q N i) -
      ((torusNMinus p q N i : ℤ) : ℂ) ^ 2 * chirp (2 * p * q * N) (torusNMinus p q N i))

/-- The dual weight `(-1)^{m (N - 1)} 4 sin (π m / p) sin (π m / q) exp (π i m² N / (2 p q))` of
the frequency `m`. -/
def torusDual (p q N m : ℕ) : ℂ :=
  (-1) ^ (m * (N - 1)) * (4 * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) : ℝ) *
    Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q))

/-- The integers `n₊` are at most `p q (N + 1)` in absolute value. -/
theorem abs_torusNPlus_le {p q N i : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hi : i < N) :
    |torusNPlus p q N i| ≤ (p : ℤ) * q * (N + 1) := by
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hi' : (i : ℤ) + 1 ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hpq : (0 : ℤ) ≤ (p : ℤ) * q := by positivity
  rw [torusNPlus, abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hq')]

/-- The integers `n₋` are at most `p q (N + 1)` in absolute value. -/
theorem abs_torusNMinus_le {p q N i : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hi : i < N) :
    |torusNMinus p q N i| ≤ (p : ℤ) * q * (N + 1) := by
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hi' : (i : ℤ) + 1 ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hpq : (0 : ℤ) ≤ (p : ℤ) * q := by positivity
  rw [torusNMinus, abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hq')]

/-- The weighted sum of a torus knot is at most `2 N (p q (N + 1))²` in modulus. -/
theorem norm_torusSum_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (N : ℕ) :
    ‖torusSum p q N‖ ≤ 2 * N * ((p : ℝ) * q * (N + 1)) ^ 2 := by
  have key : ∀ n : ℤ, |n| ≤ (p : ℤ) * q * (N + 1) →
      ‖((n : ℤ) : ℂ) ^ 2 * chirp (2 * p * q * N) n‖ ≤ ((p : ℝ) * q * (N + 1)) ^ 2 := by
    intro n hn
    rw [norm_mul, norm_chirp, mul_one, norm_pow, Complex.norm_intCast]
    have hn' : |(n : ℝ)| ≤ (p : ℝ) * q * (N + 1) := by exact_mod_cast hn
    exact pow_le_pow_left₀ (abs_nonneg _) hn' 2
  calc ‖torusSum p q N‖
      ≤ ∑ i ∈ Finset.range N,
          ‖((torusNPlus p q N i : ℤ) : ℂ) ^ 2 * chirp (2 * p * q * N) (torusNPlus p q N i) -
            ((torusNMinus p q N i : ℤ) : ℂ) ^ 2 * chirp (2 * p * q * N) (torusNMinus p q N i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, 2 * ((p : ℝ) * q * (N + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        calc _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ ((p : ℝ) * q * (N + 1)) ^ 2 + ((p : ℝ) * q * (N + 1)) ^ 2 :=
            add_le_add (key _ (abs_torusNPlus_le hp hq hi')) (key _ (abs_torusNMinus_le hp hq hi'))
          _ = 2 * ((p : ℝ) * q * (N + 1)) ^ 2 := by ring
    _ = 2 * N * ((p : ℝ) * q * (N + 1)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end GaussSum
