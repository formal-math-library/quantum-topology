/-
The Chern classes of the Hodge bundle as elementary symmetric functions.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Chern classes of the Hodge bundle and elementary symmetric polynomials

The polynomial `GromovWitten.chernClassPolynomial j` writes the class `λ_j` in the odd Chern
characters. Let `x` be a finite family whose power sums of even positive degree vanish. At the
characters of `x`, the power sums divided by factorials, the polynomial takes the value of
Mathlib's elementary symmetric polynomial `MvPolynomial.esymm` at `x`:
`FurtherNotions.aeval_chernClassPolynomial`. So `λ_j` is the `j`-th Chern class, with `x` the Chern
roots.
-/

open MvPolynomial Finset
open scoped Nat

namespace FurtherNotions

/-- Agreement with Mathlib. If the power sums of `x` of even positive degree vanish, the Chern class
polynomial at `ch_{2i+1} = (∑ x_s ^ (2i+1)) / (2i+1)!` is the elementary symmetric polynomial of the
`x_s`. -/
theorem aeval_chernClassPolynomial {σ A : Type*} [Fintype σ] [CommRing A] [Algebra ℚ A]
    (x : σ → A) (hx : ∀ k : ℕ, ∑ s, x s ^ (2 * (k + 1)) = 0) (j : ℕ) :
    aeval (fun i : ℕ => ((2 * i + 1)! : ℚ)⁻¹ • ∑ s, x s ^ (2 * i + 1))
      (GromovWitten.chernClassPolynomial j) = aeval x (esymm σ ℚ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [GromovWitten.chernClassPolynomial]
    | succ j =>
      have hn := congrArg (aeval x) (mul_esymm_eq_sum σ ℚ (j + 1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum, aeval_X] at hn
      have hj : IsUnit ((j + 1 : ℕ) : A) := by
        rw [← map_natCast (algebraMap ℚ A)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 j.succ_ne_zero)).map _
      refine hj.mul_left_cancel ?_
      have hc : ((j + 1 : ℕ) : A) * algebraMap ℚ A (1 / (j + 1 : ℚ)) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one,
          mul_one_div_cancel (Nat.cast_add_one_ne_zero j), map_one]
      rw [hn, GromovWitten.chernClassPolynomial, map_mul, aeval_C, ← mul_assoc, hc, one_mul,
        Fin.sum_univ_eq_sum_range fun i => C (((2 * i + 1)! : ℕ) : ℚ) * X i *
          GromovWitten.chernClassPolynomial (j - 2 * i), map_sum, mul_sum]
      refine sum_of_injOn (fun i => (j - 2 * i, 2 * i + 1)) ?_ ?_ ?_ ?_
      · exact fun i _ i' _ h => by simpa using (Prod.ext_iff.1 h).2
      · intro i hi
        have := Finset.mem_range.1 hi
        simp only [Finset.mem_coe, mem_filter, HasAntidiagonal.mem_antidiagonal]
        omega
      · rintro ⟨a, b⟩ hab h
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hab
        obtain ⟨k, hk⟩ : ∃ k, b = 2 * (k + 1) := by
          refine ⟨b / 2 - 1, ?_⟩
          by_contra hb
          refine h ⟨b / 2, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), Prod.ext ?_ ?_⟩
          · change j - 2 * (b / 2) = a
            omega
          · change 2 * (b / 2) + 1 = b
            omega
        rw [hk, hx k, mul_zero, mul_zero]
      · intro i hi
        have hi' := Finset.mem_range.1 hi
        have hs : (-1 : A) ^ (j + 1 + 1) * (-1) ^ (j - 2 * i) = 1 := by
          rw [← pow_add]
          exact Even.neg_one_pow ⟨j + 1 - i, by omega⟩
        have hf : algebraMap ℚ A ((2 * i + 1)! : ℕ) * algebraMap ℚ A ((2 * i + 1)! : ℚ)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_one]
        rw [map_mul, map_mul, aeval_C, aeval_X, ih _ (by omega), Algebra.smul_def, ← mul_assoc, hf,
          one_mul, mul_assoc ((-1 : A) ^ (j - 2 * i)), ← mul_assoc, hs, one_mul, mul_comm]

end FurtherNotions
