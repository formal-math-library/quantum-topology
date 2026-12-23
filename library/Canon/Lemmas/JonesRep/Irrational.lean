import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Angles that are irrational multiples of `π`

If `θ = π p / q` then `cos θ` is a root of the rational polynomial `T - 1`, `T` the Chebyshev
polynomial of degree `2 q`, and that polynomial is larger than `0` at every real number larger
than `1`. So `θ / π` is irrational as soon as `cos θ` has a conjugate over `ℚ` that is real and
larger than `1` (`irrational_div_pi_of_forall_aeval`).

Two cases are worked out.

* `2 cos θ = 1 - 2 cos (2π / r)` with `r ≥ 5` and `r ≠ 6, 10`
  (`irrational_div_pi_of_two_mul_cos_eq`): the right-hand side is `1 - ζ - ζ⁻¹` for
  `ζ = exp (2πi / r)`, its conjugates are `1 - 2 cos (2πj / r)` for `j` prime to `r`, and some
  such `j` lies strictly between `r / 3` and `r / 2` (`exists_coprime_between`), where the
  cosine is smaller than `-1 / 2`.
* `2 cos θ = 2 - √5` (`irrational_div_pi_of_two_mul_cos_eq_two_sub_sqrt_five`): the conjugate
  is `2 + √5`.

These are the angles of the rotations from which the density of the Jones representations at
the root of unity `exp (2πi / r)` is derived.
-/

namespace JonesRep

open Polynomial

/-- If every rational polynomial that vanishes at `cos θ` also vanishes at a real number
`c > 1`, then `θ` is not a rational multiple of `π`. -/
theorem irrational_div_pi_of_forall_aeval {θ c : ℝ}
    (h : ∀ P : ℚ[X], aeval (Real.cos θ) P = 0 → aeval c P = 0) (hc : 1 < c) :
    Irrational (θ / Real.pi) := by
  rintro ⟨a, ha⟩
  have hθ : θ = a * Real.pi := by
    rw [ha]; field_simp
  have hN : ((2 * a.den : ℕ) : ℤ) ≠ 0 := by
    have := a.den_pos; omega
  have h1 : (Chebyshev.T ℝ ((2 * a.den : ℕ) : ℤ)).eval (Real.cos θ) = 1 := by
    rw [Chebyshev.T_real_cos]
    have h2 : (((2 * a.den : ℕ) : ℤ) : ℝ) * θ = a.num * (2 * Real.pi) := by
      have h3 : (a : ℝ) * a.den = a.num := mod_cast Rat.mul_den_eq_num a
      rw [hθ]; push_cast; linear_combination (2 * Real.pi) * h3
    rw [h2, Real.cos_int_mul_two_pi]
  have h2 := h (Chebyshev.T ℚ ((2 * a.den : ℕ) : ℤ) - 1)
    (by rw [map_sub, Chebyshev.aeval_T, h1, map_one, sub_self])
  rw [map_sub, Chebyshev.aeval_T, map_one, sub_eq_zero] at h2
  exact (Chebyshev.one_lt_eval_T_real hN hc).ne' h2

/-- For `r ≥ 5` other than `6` and `10`, some `j` prime to `r` lies strictly between `r / 3`
and `r / 2`. -/
theorem exists_coprime_between {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) :
    ∃ j : ℕ, j.Coprime r ∧ r < 3 * j ∧ 2 * j < r := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' r
  · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' k
    · -- `r = 4 (s + 1)` and `j = 2 s + 1`
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨2 * s + 1, ?_, by omega, by omega⟩
      have h : 2 * (2 * (s + 1)) = 2 + 2 * (2 * s + 1) := by ring
      rw [h, Nat.coprime_add_mul_right_right]
      simp
    · -- `r = 4 (s + 1) + 2` and `j = 2 s + 1`
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨2 * s + 1, ?_, by omega, by omega⟩
      have h : 2 * (2 * (s + 1) + 1) = 4 + 2 * (2 * s + 1) := by ring
      rw [h, Nat.coprime_add_mul_right_right]
      exact Nat.Coprime.pow_right 2 (by simp : Nat.Coprime (2 * s + 1) 2)
  · -- `r = 2 k + 1` and `j = k`
    refine ⟨k, ?_, by omega, by omega⟩
    rw [Nat.coprime_mul_right_add_right]
    simp

/-- The value of the rational polynomial `(1 - X - X ^ (r - 1)) / 2` at the `k`-th power of
`exp (2πi / r)` is the real number `(1 - 2 cos (2πk / r)) / 2`. -/
theorem aeval_exp_pow {r : ℕ} (hr : r ≠ 0) (k : ℕ) :
    aeval (Complex.exp (2 * Real.pi * Complex.I / r) ^ k)
        (C (1 / 2 : ℚ) * (1 - X - X ^ (r - 1))) =
      (((1 - 2 * Real.cos (2 * Real.pi * k / r)) / 2 : ℝ) : ℂ) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / r) with hζ
  have h1 : ζ ^ r = 1 := (Complex.isPrimitiveRoot_exp r hr).pow_eq_one
  have h2 : (ζ ^ k) ^ (r - 1) * ζ ^ k = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hr), ← pow_mul, mul_comm,
      pow_mul, h1, one_pow]
  have h3 : ζ ^ k = Complex.exp (((2 * Real.pi * k / r : ℝ) : ℂ) * Complex.I) := by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : (ζ ^ k) ^ (r - 1) =
      Complex.exp (-((2 * Real.pi * k / r : ℝ) : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg, ← h3]; exact eq_inv_of_mul_eq_one_left h2
  have h5 : aeval (ζ ^ k) (C (1 / 2 : ℚ) * (1 - X - X ^ (r - 1))) =
      (1 / 2 : ℂ) * (1 - ζ ^ k - (ζ ^ k) ^ (r - 1)) := by
    simp
  rw [h5, h4, h3]
  push_cast
  rw [Complex.cos]
  ring

/-- If `2 cos θ = 1 - 2 cos (2π / r)` with `r ≥ 5` other than `6` and `10`, then `θ` is not a
rational multiple of `π`. -/
theorem irrational_div_pi_of_two_mul_cos_eq {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {θ : ℝ} (h : 2 * Real.cos θ = 1 - 2 * Real.cos (2 * Real.pi / r)) :
    Irrational (θ / Real.pi) := by
  obtain ⟨j, hj, hj1, hj2⟩ := exists_coprime_between h5 h6 h10
  have hr : r ≠ 0 := by omega
  have hr' : (0 : ℝ) < r := by positivity
  set ζ := Complex.exp (2 * Real.pi * Complex.I / r) with hζ
  have hζp : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr
  have hconj : minpoly ℚ ζ = minpoly ℚ (ζ ^ j) := by
    rw [← cyclotomic_eq_minpoly_rat hζp (Nat.pos_of_ne_zero hr),
      ← cyclotomic_eq_minpoly_rat (hζp.pow_of_coprime j hj) (Nat.pos_of_ne_zero hr)]
  refine irrational_div_pi_of_forall_aeval (c := (1 - 2 * Real.cos (2 * Real.pi * j / r)) / 2)
    (fun P hP => ?_) ?_
  · have h1 : aeval ζ (P.comp (C (1 / 2 : ℚ) * (1 - X - X ^ (r - 1)))) = 0 := by
      have h0 := aeval_exp_pow hr 1
      rw [pow_one] at h0
      have h00 : (1 - 2 * Real.cos (2 * Real.pi * (1 : ℕ) / r)) / 2 = Real.cos θ := by
        push_cast; rw [mul_one]; linarith
      rw [aeval_comp, h0, h00, ← Complex.coe_algebraMap, aeval_algebraMap_apply, hP, map_zero]
    have h2 : aeval (ζ ^ j) (P.comp (C (1 / 2 : ℚ) * (1 - X - X ^ (r - 1)))) = 0 := by
      have hd := minpoly.dvd ℚ ζ h1
      rw [hconj] at hd
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ _)
    rw [aeval_comp, aeval_exp_pow hr j, ← Complex.coe_algebraMap, aeval_algebraMap_apply] at h2
    exact (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
  · have hx1 : Real.pi - Real.pi / 3 < 2 * Real.pi * j / r := by
      rw [lt_div_iff₀ hr']
      have : (r : ℝ) < 3 * j := by exact_mod_cast hj1
      nlinarith [Real.pi_pos]
    have hx2 : 2 * Real.pi * j / r ≤ Real.pi := by
      rw [div_le_iff₀ hr']
      have : (2 : ℝ) * j < r := by exact_mod_cast hj2
      nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hx2 hx1
    rw [Real.cos_pi_sub, Real.cos_pi_div_three] at this
    linarith

/-- The minimal polynomial of `√5` over `ℚ` is `X ^ 2 - 5`. -/
theorem minpoly_sqrt_five : minpoly ℚ (Real.sqrt 5) = X ^ 2 - C 5 := by
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt Nat.prime_five
  have hroot : aeval (Real.sqrt 5) (X ^ 2 - C 5 : ℚ[X]) = 0 := by
    simp [Real.sq_sqrt]
  have hmonic : (X ^ 2 - C 5 : ℚ[X]).Monic := monic_X_pow_sub_C 5 (by norm_num)
  have hint : IsIntegral ℚ (Real.sqrt 5) := ⟨_, hmonic, hroot⟩
  have hdeg : 2 ≤ (minpoly ℚ (Real.sqrt 5)).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    rintro ⟨q, hq⟩
    exact h5 ⟨q, by simpa using hq⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.dvd ℚ _ hroot) ?_).symm
  rw [natDegree_X_pow_sub_C]
  exact hdeg

/-- If `2 cos θ = 2 - √5`, then `θ` is not a rational multiple of `π`. -/
theorem irrational_div_pi_of_two_mul_cos_eq_two_sub_sqrt_five {θ : ℝ}
    (h : 2 * Real.cos θ = 2 - Real.sqrt 5) : Irrational (θ / Real.pi) := by
  refine irrational_div_pi_of_forall_aeval (c := (2 + Real.sqrt 5) / 2) (fun P hP => ?_) ?_
  · have h1 : aeval (Real.sqrt 5) (P.comp (C 1 - C (1 / 2 : ℚ) * X)) = 0 := by
      have h0 : aeval (Real.sqrt 5) (C 1 - C (1 / 2 : ℚ) * X) = Real.cos θ := by
        simp; linarith
      rw [aeval_comp, h0, hP]
    have h2 : aeval (-Real.sqrt 5) (P.comp (C 1 - C (1 / 2 : ℚ) * X)) = 0 := by
      refine aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ _ h1) ?_
      rw [minpoly_sqrt_five]
      simp [Real.sq_sqrt]
    have h3 : aeval (-Real.sqrt 5) (C 1 - C (1 / 2 : ℚ) * X) = (2 + Real.sqrt 5) / 2 := by
      simp; ring
    rwa [aeval_comp, h3] at h2
  · linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)]

end JonesRep
