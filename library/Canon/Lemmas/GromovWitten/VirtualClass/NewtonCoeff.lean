/-
The monic polynomial whose zeros have given power sums.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The monic polynomial with given power sums

By Newton's identities the coefficients of a monic polynomial are polynomials in the power sums of
its zeros.  So any numbers are the power sums of the zeros of a polynomial.

## Main definitions

* `GromovWitten.newtonCoeff`: the coefficients.

## Main results

* `GromovWitten.newtonCoeff_powerSum`: the coefficients of a polynomial with given zeros.
* `GromovWitten.hasFDerivAt_newtonCoeff`: the derivative at zero.
-/

open Polynomial

noncomputable section

namespace GromovWitten

/-- The coefficient of `X ^ (r - m)` in the **monic polynomial** of degree `r` whose zeros have the
power sums `σ`. -/
def newtonCoeff (σ : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 1 else -(m : ℂ)⁻¹ * ∑ a : Fin m, newtonCoeff σ a * σ (m - a)
termination_by m
decreasing_by exact a.2

variable {σ : ℕ → ℂ} {m : ℕ}

/-- The polynomial is monic. -/
@[simp]
theorem newtonCoeff_zero : newtonCoeff σ 0 = 1 := by
  rw [newtonCoeff, if_pos rfl]

/-- **Newton's identities.** -/
theorem newtonCoeff_of_pos (hm : 0 < m) :
    newtonCoeff σ m = -(m : ℂ)⁻¹ * ∑ a : Fin m, newtonCoeff σ a * σ (m - a) := by
  rw [newtonCoeff, if_neg hm.ne']

/-- The coefficient of `X ^ (r - m)` depends on the power sums of degree at most `m`. -/
theorem newtonCoeff_congr {σ' : ℕ → ℂ} (h : ∀ l, 0 < l → l ≤ m → σ l = σ' l) :
    newtonCoeff σ m = newtonCoeff σ' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [newtonCoeff_of_pos hm, newtonCoeff_of_pos hm]
      refine congrArg (-(m : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
      rw [ih a a.2 fun l h1 h2 => h l h1 (h2.trans a.2.le), h _ (Nat.sub_pos_of_lt a.2)
        (Nat.sub_le _ _)]

/-- The coefficients of the polynomial with given zeros. -/
theorem newtonCoeff_powerSum (B : Multiset ℂ) (m : ℕ) :
    newtonCoeff (fun l => powerSum l B) m = rootCoeff B m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := natCast_mul_rootCoeff B m
      rw [newtonCoeff_of_pos hm, ← mul_right_inj' (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0), h,
        ← mul_assoc, mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), neg_one_mul,
        Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => if a < m then rootCoeff B a * powerSum b B else 0), Finset.sum_range_succ,
        if_neg (lt_irrefl m), add_zero, Finset.sum_range]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [ih a a.2, if_pos a.2])

/-- The coefficients are homogeneous. -/
theorem newtonCoeff_pow_mul (t : ℂ) (m : ℕ) :
    newtonCoeff (fun l => t ^ l * σ l) m = t ^ m * newtonCoeff σ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [newtonCoeff_of_pos hm, newtonCoeff_of_pos hm, mul_left_comm, Finset.mul_sum Finset.univ _
        (t ^ m)]
      refine congrArg (-(m : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
      rw [ih a a.2, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' a.2.le]

/-- The power sums vanish when the coefficients do. -/
theorem eq_zero_of_newtonCoeff {n : ℕ} (h : ∀ l, 0 < l → l ≤ n → newtonCoeff σ l = 0) (hm : 0 < m)
    (hn : m ≤ n) : σ m = 0 := by
  have h1 := h m hm hn
  rw [newtonCoeff_of_pos hm, Finset.sum_eq_single (⟨0, hm⟩ : Fin m) (fun a _ ha => ?_)
    fun h => absurd (Finset.mem_univ _) h] at h1
  · simpa [hm.ne'] using h1
  · rw [h a (Nat.pos_of_ne_zero fun h0 => ha (Fin.ext h0)) (a.2.le.trans hn), zero_mul]

/-- The coefficients are continuous. -/
theorem continuous_newtonCoeff {X : Type*} [TopologicalSpace X] {σ : X → ℕ → ℂ}
    (h : ∀ l, Continuous fun x => σ x l) (m : ℕ) : Continuous fun x => newtonCoeff (σ x) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using continuous_const
    · simp only [newtonCoeff_of_pos hm]
      exact continuous_const.mul (continuous_finsetSum _ fun a _ => (ih a a.2).mul (h _))

/-- The polynomial with the power sums zero. -/
theorem newtonCoeff_fun_zero (hm : 0 < m) : newtonCoeff (fun _ => 0) m = 0 := by
  simp [newtonCoeff_of_pos hm]

/-- **The derivative** of the coefficients at the power sums zero. -/
theorem hasFDerivAt_newtonCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (σ : ℕ → V →L[ℂ] ℂ) (m : ℕ) :
    HasFDerivAt (fun v => newtonCoeff (fun l => σ l v) m) (-(m : ℂ)⁻¹ • σ m) 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [newtonCoeff_zero]
      exact (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) (0 : V)).congr_fderiv (by ext; simp)
    · simp only [newtonCoeff_of_pos hm]
      refine ((HasFDerivAt.fun_sum fun (a : Fin m) _ =>
        (ih a a.2).mul (σ (m - a)).hasFDerivAt).const_mul _).congr_fderiv ?_
      ext v
      have h : ∑ a : Fin m, newtonCoeff (fun _ => 0) a * σ (m - a) v = σ m v := by
        refine (Finset.sum_eq_single (⟨0, hm⟩ : Fin m) (fun a _ ha => ?_)
          fun h => absurd (Finset.mem_univ _) h).trans (by simp)
        rw [newtonCoeff_fun_zero (Nat.pos_of_ne_zero fun h0 => ha (Fin.ext h0)), zero_mul]
      simp [h]

/-- The product of the `1 - b X` in terms of the coefficients of that of the `X - b`. -/
theorem prod_one_sub_C_mul_X (B : Multiset ℂ) : (B.map fun b => 1 - C b * X).prod =
    ∑ l ∈ Finset.range (Multiset.card B + 1), C (rootCoeff B l) * X ^ l := by
  have h : (B.map fun b => 1 - C b * X).prod =
      reflect (Multiset.card B) (B.map fun b => X - C b).prod := by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons b B ih =>
      have h1 : (B.map fun b => X - C b).prod.natDegree ≤ Multiset.card B :=
        (natDegree_multiset_prod_X_sub_C_eq_card B).le
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih,
        Multiset.card_cons, add_comm (Multiset.card B), reflect_mul _ _ (natDegree_X_sub_C_le b) h1,
        reflect_sub, reflect_one_X, reflect_C, pow_one]
  ext l
  rw [h, coeff_reflect, prod_X_sub_C_eq_sum_rootCoeff, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range_succ_iff.1 hk
  rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rcases le_or_gt l (Multiset.card B) with hl | hl
  · rw [revAt_le hl]
    omega
  · rw [revAt_eq_self_of_lt hl]
    omega

end GromovWitten
