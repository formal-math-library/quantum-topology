import Canon.Lemmas.GaussSum.BoundarySum
import Canon.Lemmas.GaussSum.SinCosSum
import Canon.Lemmas.GaussSum.TorusFourier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# A linear lower bound for the quadratic exponential sum of a torus knot

For coprime `p, q ≥ 2` the weighted sum `GaussSum.torusSum p q N` of Gaussian phases grows at
least linearly in `N` along the `N` at which the unweighted sum `GaussSum.torusZero p q N`
vanishes.  Together with the polynomial upper bound `GaussSum.norm_torusSum_le` this shows that
the logarithm of its modulus is `o(N)`.

The finite Fourier transform writes the weighted sum as
`N² Γ A(N) / (2 p q) - 2 N ε ∑ D(m) V(m)` with `Γ` a Gauss sum of modulus `√(2 p q N)`, `ε` of
modulus one, `D(m)` the dual weights, `A(N) = ∑ m² D(m)` and `V(m)` the boundary sums.  The
boundary sums have explicit limits up to terms tending to zero, and the main terms add up to
`-2 p q` by the trigonometric identity `GaussSum.sum_sin_mul_sin_div_cos_sq`; so the second part
is `4 p q N ε` up to an error of modulus at most `2 N`.  The coefficient `A(N)` depends on `N`
only modulo `4 p q`: either it vanishes, and the second part alone gives the bound, or its
modulus is bounded below by a positive constant, and the first part, of order `N² √N`, dominates.

## Main results

* `GaussSum.eventually_le_norm_torusSum`: `N ≤ ‖torusSum p q N‖` for all large `N` with
  `torusZero p q N = 0`.
-/

open Finset Complex

noncomputable section

namespace GaussSum

/-- The dual weights are at most `4` in modulus. -/
private theorem norm_torusDual_le (p q N m : ℕ) : ‖torusDual p q N m‖ ≤ 4 := by
  have h1 : ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q))‖ = 1 := by
    have h : Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q) =
        ((Real.pi * (m : ℝ) ^ 2 * N / (2 * p * q) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [torusDual, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h1, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
  have h2 := Real.abs_sin_le_one (Real.pi * m / p)
  have h3 := Real.abs_sin_le_one (Real.pi * m / q)
  have h4 : |(4 : ℝ)| = 4 := by norm_num
  rw [h4]
  nlinarith [abs_nonneg (Real.sin (Real.pi * m / p)), abs_nonneg (Real.sin (Real.pi * m / q))]

/-- The dual weights depend on `N ≥ 1` only modulo `4 p q`. -/
private theorem torusDual_add_period {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) : torusDual p q (N + 4 * p * q) m = torusDual p q N m := by
  have h1 : m * (N + 4 * p * q - 1) = m * (N - 1) + 2 * (2 * p * q * m) := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have h : k + 1 + 4 * p * q - 1 = k + 4 * p * q := by omega
    rw [h, Nat.add_sub_cancel]
    ring
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h2 : Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * ((N + 4 * p * q : ℕ) : ℂ) /
      (2 * p * q)) = Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q)) := by
    have h : Real.pi * Complex.I * (m : ℂ) ^ 2 * ((N + 4 * p * q : ℕ) : ℂ) / (2 * p * q) =
        Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q) +
          ((m ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h3 : (-1 : ℂ) ^ (2 * (2 * p * q * m)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [torusDual, torusDual, h1, h2, pow_add, h3, mul_one]

/-- A positive lower bound for the positive values of a function on a finite set. -/
private theorem exists_pos_le_of_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, 0 < f i → d ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, h⟩ := ih
    by_cases hfa : 0 < f a
    · refine ⟨min d (f a), lt_min hd hfa, fun i hi hfi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi hfi)
    · refine ⟨d, hd, fun i hi hfi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact absurd hfi hfa
      · exact h i hi hfi

/-- The sum of the dual weights against the squares of the frequencies is bounded away from
zero where it does not vanish: it depends on `N ≥ 1` only modulo `4 p q`. -/
private theorem exists_pos_le_norm_sum_sq_mul_torusDual {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m ≠ 0 →
      d ≤ ‖∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m‖ := by
  obtain ⟨d, hd, h⟩ := exists_pos_le_of_finset (Finset.Icc 1 (4 * p * q))
    fun N => ‖∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m‖
  have hred : ∀ N : ℕ, 1 ≤ N → ∃ n ∈ Finset.Icc 1 (4 * p * q),
      ∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m =
        ∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q n m := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      by_cases hle : N ≤ 4 * p * q
      · exact ⟨N, Finset.mem_Icc.2 ⟨hN, hle⟩, rfl⟩
      · have hpq : 0 < 4 * p * q := by positivity
        obtain ⟨n, hn, hn'⟩ := ih (N - 4 * p * q) (by omega) (by omega)
        refine ⟨n, hn, ?_⟩
        rw [← hn']
        refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : N = N - 4 * p * q + 4 * p * q := by omega
        conv_lhs => rw [h1]
        rw [torusDual_add_period hp hq (by omega)]
  refine ⟨d, hd, fun N hN hne => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hred N hN
  rw [hn'] at hne ⊢
  exact h n hn (norm_pos_iff.2 hne)

/-- The error term in the asymptotics of the boundary sums of a torus knot. -/
private def torusError (p q m N : ℕ) : ℂ :=
  boundarySum m (2 * p * q) N - 1 / 4 +
    (-1) ^ (m * N) * Complex.exp (-(Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q))) /
      (4 * (Real.cos (Real.pi * m / (2 * p * q)) : ℂ) ^ 2)

/-- The error term of a frequency `1 ≤ m < p q` tends to zero. -/
private theorem tendsto_torusError {p q m : ℕ} (hm : 1 ≤ m) (hmM : m < p * q) :
    Filter.Tendsto (torusError p q m) Filter.atTop (nhds 0) := by
  have h := tendsto_boundarySum m (2 * p * q) hm (by rw [mul_assoc]; omega)
  refine h.congr fun N => ?_
  simp only [torusError, Nat.cast_mul, Nat.cast_ofNat]

/-- The dual weight of a frequency times the main term of its boundary sum is real and does not
depend on `N`. -/
private theorem torusDual_mul_main {p q N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    torusDual p q N m *
        ((-1) ^ (m * N) * Complex.exp (-(Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q))) /
          (4 * (Real.cos (Real.pi * m / (2 * p * q)) : ℂ) ^ 2)) =
      (((-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
        Real.cos (Real.pi * m / (2 * p * q)) ^ 2 : ℝ) : ℂ) := by
  have hsign : (-1 : ℂ) ^ (m * (N - 1)) * (-1) ^ (m * N) = (-1) ^ m := by
    have h : m * (N - 1) + m * N = 2 * (m * (N - 1)) + m := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [← pow_add, h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hX : Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q)) *
      Complex.exp (-(Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have key : ∀ a b X Y s₁ s₂ C e : ℂ, a * b = e → X * Y = 1 →
      a * (4 * s₁ * s₂) * X * (b * Y / (4 * C ^ 2)) = e * s₁ * s₂ / C ^ 2 := by
    intro a b X Y s₁ s₂ C e h1 h2
    linear_combination (s₁ * s₂ / C ^ 2) * (X * Y) * h1 + (s₁ * s₂ / C ^ 2) * e * h2
  rw [torusDual]
  push_cast
  exact key _ _ _ _ _ _ _ _ hsign hX

/-- The dual weight of a frequency times its boundary sum, with the main term of the boundary
sum split off. -/
private theorem torusDual_mul_boundarySum {p q N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    torusDual p q N m * boundarySum m (2 * p * q) N =
      torusDual p q N m * torusError p q m N + torusDual p q N m / 4 -
        (((-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
          Real.cos (Real.pi * m / (2 * p * q)) ^ 2 : ℝ) : ℂ) := by
  rw [← torusDual_mul_main hN m, torusError]
  ring

/-- If the dual weights add up to zero, their sum against the boundary sums is `-2 p q` up to the
error terms. -/
private theorem sum_torusDual_mul_boundarySum {p q N : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) (hN : 1 ≤ N)
    (h0 : ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m = 0) :
    ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * boundarySum m (2 * p * q) N =
      ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * torusError p q m N - 2 * p * q := by
  rw [Finset.sum_congr rfl fun m _ => torusDual_mul_boundarySum hN m, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div, h0, zero_div, add_zero, ← Complex.ofReal_sum,
    sum_sin_mul_sin_div_cos_sq p q hp hq hpq]
  push_cast
  ring

/-- The sum of the dual weights against the error terms is eventually at most `1` in modulus. -/
private theorem eventually_norm_sum_torusDual_mul_torusError_le (p q : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ‖∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * torusError p q m N‖ ≤ 1 := by
  have h : Filter.Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * torusError p q m N)
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Ico 1 (p * q))]
    refine tendsto_finsetSum _ fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
    refine squeeze_zero_norm (a := fun N => 4 * ‖torusError p q m N‖) (fun N => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_torusDual_le p q N m) (norm_nonneg _)
    · have h1 := (tendsto_torusError hm1 hm2).norm
      rw [norm_zero] at h1
      simpa using h1.const_mul 4
  have h2 := h.norm
  rw [norm_zero] at h2
  exact h2.eventually_le_const one_pos

/-- **The linear lower bound for the sums of a torus knot.**  For coprime `p, q ≥ 2` and all
large `N` at which the unweighted sum vanishes, the weighted sum is at least `N` in modulus. -/
theorem eventually_le_norm_torusSum (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    ∀ᶠ N : ℕ in Filter.atTop, torusZero p q N = 0 → (N : ℝ) ≤ ‖torusSum p q N‖ := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨d, hd, hA⟩ := exists_pos_le_norm_sum_sq_mul_torusDual hp0 hq0
  have hP : (8 : ℝ) ≤ 2 * p * q := by
    have h1 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  filter_upwards [eventually_norm_sum_torusDual_mul_torusError_le p q,
    Filter.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4 * (p : ℝ) * q + 3) * (2 * p * q) / d)]
    with N hS hN hNd h0
  -- the Gauss sum does not vanish, so the dual weights add up to zero
  have hG1 : 1 ≤ ‖chirpSum (2 * p * q * N)‖ := by
    rw [norm_chirpSum _ ⟨p * q * N, by ring⟩, Real.one_le_sqrt]
    exact_mod_cast Nat.succ_le_of_lt (by positivity)
  have hG0 : chirpSum (2 * p * q * N) ≠ 0 := fun h => by
    rw [h, norm_zero] at hG1
    linarith
  have hpq0 : (2 * (p : ℂ) * q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hp0.ne')) (Nat.cast_ne_zero.2 hq0.ne')
  have hD : ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m = 0 := by
    have h := torusZero_eq p q N hp hq hpq hN
    rw [h0] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (div_ne_zero hG0 hpq0)
    · exact h'
  -- the weighted sum, with the main terms of the boundary sums evaluated
  have hT := torusSum_eq p q N hp hq hpq hN hD
  rw [sum_torusDual_mul_boundarySum hp hq hpq hN hD] at hT
  have he : ‖Complex.exp (-(Real.pi * Complex.I * (p * q * N : ℕ) / 2))‖ = 1 := by
    have h : -(Real.pi * Complex.I * ((p * q * N : ℕ) : ℂ) / 2) =
        ((-(Real.pi * ((p * q * N : ℕ) : ℝ) / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  generalize Complex.exp (-(Real.pi * Complex.I * (p * q * N : ℕ) / 2)) = e at hT he
  generalize chirpSum (2 * p * q * N) = G at hT hG1
  generalize ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * torusError p q m N = S at hT hS
  have hA' := hA N hN
  generalize ∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m = A at hT hA'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT2 : ‖(2 : ℂ) * N * e * S‖ ≤ 2 * N := by
    rw [norm_mul, norm_mul, norm_mul, he, Complex.norm_natCast, Complex.norm_two, mul_one]
    exact mul_le_of_le_one_right (by positivity) hS
  have hT3 : ‖(4 : ℂ) * p * q * N * e‖ = 4 * p * q * N := by
    rw [norm_mul, he, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
    norm_num
  by_cases hA0 : A = 0
  · have hT' : torusSum p q N = 4 * p * q * N * e - 2 * N * e * S := by
      rw [hT, hA0]
      ring
    have h1 := norm_sub_norm_le ((4 : ℂ) * p * q * N * e) (2 * N * e * S)
    rw [← hT', hT3] at h1
    nlinarith
  · have hdA := hA' hA0
    have hT' : torusSum p q N =
        (N : ℂ) ^ 2 * G / (2 * p * q) * A - (2 * N * e * S - 4 * p * q * N * e) := by
      rw [hT]
      ring
    have hT1 : ‖(N : ℂ) ^ 2 * G / (2 * p * q) * A‖ = (N : ℝ) ^ 2 * ‖G‖ / (2 * p * q) * ‖A‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_two]
    have h4 : ‖2 * N * e * S - 4 * p * q * N * e‖ ≤ 2 * N + 4 * p * q * N :=
      (norm_sub_le _ _).trans (by rw [hT3]; linarith)
    have h5 := norm_sub_norm_le ((N : ℂ) ^ 2 * G / (2 * p * q) * A)
      (2 * N * e * S - 4 * p * q * N * e)
    rw [← hT', hT1] at h5
    have h6 : (4 * (p : ℝ) * q + 3) * (2 * p * q) ≤ N * d := by rwa [div_le_iff₀ hd] at hNd
    have hPpos : (0 : ℝ) < 2 * p * q := by linarith
    have h7 : (N : ℝ) * (4 * p * q + 3) ≤ (N : ℝ) ^ 2 * ‖G‖ / (2 * p * q) * ‖A‖ := by
      have h8 : (N : ℝ) ^ 2 * 1 / (2 * p * q) * d ≤ (N : ℝ) ^ 2 * ‖G‖ / (2 * p * q) * ‖A‖ := by
        gcongr
      refine le_trans ?_ h8
      rw [mul_one, div_mul_eq_mul_div, le_div_iff₀ hPpos]
      nlinarith
    linarith

end GaussSum
