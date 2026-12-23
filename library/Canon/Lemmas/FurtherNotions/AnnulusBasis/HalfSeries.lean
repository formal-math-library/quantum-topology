/-
The derivatives of the exponential of power sums.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# The exponential of power sums on one side

## Main definitions

* `FurtherNotions.AnnulusBasis.degree`: the degrees of the variables of two sides.
* `FurtherNotions.AnnulusBasis.halfSeries f ε q c`: the coefficients of `c exp (∑ q_k p_k t^k / k)` in
  power sums with the indices `f`, read at the multiples of the sign `ε`.

## Main results

* `FurtherNotions.AnnulusBasis.smul_pderiv_halfSeries`: their derivatives.
-/

noncomputable section

open MvPolynomial SymmetricFunction
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

namespace FurtherNotions.AnnulusBasis

/-- The degrees of the variables: `1, 2, …` on the left and `-1, -2, …` on the right. -/
def degree : ℕ ⊕ ℕ → ℤ :=
  Sum.elim (fun k => k + 1) fun k => -(k + 1)

/-- Different variables have different degrees. -/
theorem degree_injective : Function.Injective degree := by
  rintro (i | i) (j | j) h <;> simp only [degree, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (by omega)
  · omega
  · omega
  · exact congrArg Sum.inr (by omega)

/-- No variable has the degree zero. -/
theorem degree_ne_zero (i : ℕ ⊕ ℕ) : degree i ≠ 0 := by
  rcases i with i | i <;> simp only [degree, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- Every other integer is a degree. -/
theorem exists_degree_eq {m : ℤ} (hm : m ≠ 0) : ∃ i, degree i = m := by
  rcases lt_or_gt_of_ne hm with h | h
  · exact ⟨Sum.inr (m.natAbs - 1), by simp only [degree, Sum.elim_inr]; omega⟩
  · exact ⟨Sum.inl (m.natAbs - 1), by simp only [degree, Sum.elim_inl]; omega⟩

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients of `exp (∑ q_k p_k t^k / k)`, the variable of index `k` being `p_(k+1)`. -/
def powerSumExp (q : ℕ → K) (m : ℕ) : MvPolynomial ℕ K :=
  completeOfPowerSum (fun j => C (q j) * X (j - 1)) m

/-- The derivative by `p_(k+1)` lowers the index by `k + 1`. -/
theorem smul_pderiv_powerSumExp (q : ℕ → K) (k m : ℕ) :
    ((k : K) + 1) • pderiv k (powerSumExp q m) =
      if k + 1 ≤ m then q (k + 1) • powerSumExp q (m - (k + 1)) else 0 := by
  classical
  have h := derivation_completeOfPowerSum ((pderiv k).restrictScalars ℚ)
    (fun j => C (q j) * (X (j - 1) : MvPolynomial ℕ K)) m
  have hterm : ∀ x ∈ antidiagonal m, x.1 ≠ k + 1 →
      ((x.1 : ℚ)⁻¹ • (pderiv k).restrictScalars ℚ (C (q x.1) * (X (x.1 - 1) : MvPolynomial ℕ K))) *
        completeOfPowerSum (fun j => C (q j) * (X (j - 1) : MvPolynomial ℕ K)) x.2 = 0 :=
    fun x _ hx => by
      rcases Nat.eq_zero_or_pos x.1 with h0 | h0
      · rw [h0, Nat.cast_zero, inv_zero, zero_smul, zero_mul]
      · change (_ • pderiv k _) * _ = 0
        rw [pderiv_C_mul, pderiv_X_of_ne (by omega), mul_zero, smul_zero, zero_mul]
  refine (congrArg _ h).trans ?_
  split_ifs with hk
  · rw [Finset.sum_eq_single (k + 1, m - (k + 1)) (fun x hx hne => hterm x hx fun e => hne ?_)
      fun hn => absurd (mem_antidiagonal.2 (Nat.add_sub_cancel' hk)) hn]
    · change ((k : K) + 1) • (((k + 1 : ℕ) : ℚ)⁻¹ • pderiv k (C (q (k + 1)) *
        (X (k + 1 - 1) : MvPolynomial ℕ K)) * powerSumExp q (m - (k + 1))) = _
      rw [pderiv_C_mul, Nat.add_sub_cancel, pderiv_X_self, mul_one, smul_mul_assoc, C_mul',
        ← Rat.cast_smul_eq_qsmul K, smul_smul, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ,
        mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul]
    · rw [← mem_antidiagonal.1 hx, ← e, Nat.add_sub_cancel_left]
  · rw [Finset.sum_eq_zero fun x hx => hterm x hx fun e => hk ?_, smul_zero]
    have := mem_antidiagonal.1 hx
    omega

/-- The coefficients of `c exp (∑ κ_(ε k) p_(ε k) t^k / k)` in the variables with indices `f`, read
at the multiples of the sign `ε`. -/
def halfSeries (f : ℕ → ℕ ⊕ ℕ) (ε : ℤ) (κ : ℤ → K) (c : K) (n : ℤ) : MvPolynomial (ℕ ⊕ ℕ) K :=
  if 0 ≤ ε * n then c • rename f (powerSumExp (fun j => κ (ε * j)) (ε * n).natAbs) else 0

variable {f : ℕ → ℕ ⊕ ℕ} {ε : ℤ} {κ : ℤ → K} {c : K}

/-- The term with the index zero. -/
theorem halfSeries_zero : halfSeries f ε κ c 0 = C c := by
  simp [halfSeries, powerSumExp, completeOfPowerSum, C_eq_smul_one]

omit [CharZero K] in
/-- A renamed polynomial is one in the new variables. -/
theorem rename_mem_supported (f : ℕ → ℕ ⊕ ℕ) (p : MvPolynomial ℕ K) :
    rename f p ∈ supported K (Set.range f) := by
  classical
  refine mem_supported.2 fun i hi => ?_
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename f p hi)
  exact ⟨j, hj⟩

/-- The terms are polynomials in the variables with indices `f`. -/
theorem halfSeries_mem_supported (n : ℤ) : halfSeries f ε κ c n ∈ supported K (Set.range f) := by
  rw [halfSeries]
  split_ifs
  · exact Subalgebra.smul_mem _ (rename_mem_supported f _) _
  · exact zero_mem _

/-- The derivative by the variable of the degree `ε (k + 1)` lowers the index by this degree. -/
theorem smul_pderiv_halfSeries (hf : Function.Injective f) (hε : ε * ε = 1) (k : ℕ) (n : ℤ) :
    ((k : K) + 1) • pderiv (f k) (halfSeries f ε κ c n) =
      κ (ε * (k + 1)) • halfSeries f ε κ c (n - ε * (k + 1)) := by
  have e : ε * (n - ε * (k + 1)) = ε * n - (k + 1) := by linear_combination (-(k : ℤ) - 1) * hε
  rw [halfSeries, halfSeries, e]
  rcases lt_or_ge (ε * n) 0 with h | h
  · rw [if_neg (by omega), if_neg (by omega), map_zero, smul_zero, smul_zero]
  · rw [if_pos h, Derivation.map_smul, pderiv_rename hf, smul_comm _ c, ← map_smul,
      smul_pderiv_powerSumExp]
    split_ifs with h1 h2 h2
    · rw [map_smul, smul_comm c, show (ε * n - (k + 1)).natAbs = (ε * n).natAbs - (k + 1) by omega]
      push_cast
      rfl
    · omega
    · omega
    · rw [map_zero, smul_zero, smul_zero]

end FurtherNotions.AnnulusBasis
