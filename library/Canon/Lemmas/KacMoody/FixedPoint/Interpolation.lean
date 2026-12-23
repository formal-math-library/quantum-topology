/-
A rational function with few poles and a polynomial part of low degree has few zeros.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Partial fractions with many zeros

Let `t` be an injective family of points of a field. A combination
`∑_{p ∈ P} d_p / (t_p - z) + ∑_{n < m} e_n z ^ n` of simple poles at the points of a finite set
`P` and of a polynomial of degree less than `m` that vanishes at `|P| + m` further points of
the family is zero: all the `d_p` and all the `e_n` vanish
(`KacMoody.FixedPoint.eq_zero_of_sum_inv_add_sum_pow_eq_zero`). This is the invertibility of
the matrices of Cauchy and Vandermonde type that describe the maps `ρ` of Rouquier's 2-category
in the fixed-point model of `sl₂`.
-/

namespace KacMoody.FixedPoint

open Polynomial

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- If `∑_{p ∈ P} d_p / (t_p - t_z) + ∑_{n < m} e_n t_z ^ n = 0` for all `z` in a set `Z` of at
least `|P| + m` indices disjoint from `P`, and the points `t_i` are distinct, then all the
coefficients `d_p` and `e_n` vanish. -/
theorem eq_zero_of_sum_inv_add_sum_pow_eq_zero {t : ι → K} (ht : Function.Injective t)
    {P Z : Finset ι} (hPZ : Disjoint P Z) {m : ℕ} (hcard : P.card + m ≤ Z.card) (d : ι → K)
    (e : ℕ → K)
    (h : ∀ z ∈ Z, ∑ p ∈ P, d p * (t p - t z)⁻¹ + ∑ n ∈ Finset.range m, e n * t z ^ n = 0) :
    (∀ p ∈ P, d p = 0) ∧ ∀ n < m, e n = 0 := by
  set E : K[X] := ∑ n ∈ Finset.range m, C (e n) * X ^ n with hE
  set F : K[X] := ∑ p ∈ P, C (d p) * ∏ q ∈ P.erase p, (C (t q) - X) +
    E * ∏ q ∈ P, (C (t q) - X) with hF
  have hne : ∀ p ∈ P, ∀ z ∈ Z, t p - t z ≠ 0 := fun p hp z hz =>
    sub_ne_zero.2 fun hpz => Finset.disjoint_left.1 hPZ hp (ht hpz ▸ hz)
  -- the numerator `F` vanishes at the points of `Z`
  have hroot : ∀ z : Z, F.eval (t z) = 0 := by
    rintro ⟨z, hz⟩
    have h1 : F.eval (t z) = (∏ q ∈ P, (t q - t z)) *
        (∑ p ∈ P, d p * (t p - t z)⁻¹ + ∑ n ∈ Finset.range m, e n * t z ^ n) := by
      simp only [hF, hE, eval_add, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
        eval_pow]
      rw [mul_add, Finset.mul_sum, mul_comm (∑ n ∈ Finset.range m, e n * t z ^ n)]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mul_prod_erase P _ hp]
      have := hne p hp z hz
      field_simp
    rw [h1, h z hz, mul_zero]
  -- the degree of `F` is less than the number of its zeros
  have hdeg1 : ∀ s : Finset ι, (∏ q ∈ s, (C (t q) - X)).natDegree ≤ s.card := by
    intro s
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans (by simp)
    exact (natDegree_sub_le _ _).trans (by simp)
  have hF0 : F = 0 := by
    rcases Nat.eq_zero_or_pos (P.card + m) with h0 | hpos
    · have hP : P = ∅ := Finset.card_eq_zero.1 (by omega)
      have hm : m = 0 := by omega
      simp [hF, hE, hP, hm]
    · refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
        (ht.comp Subtype.val_injective) hroot ?_
      rw [Fintype.card_coe]
      have hd : F.natDegree ≤ P.card + m - 1 := by
        refine natDegree_add_le_of_degree_le ?_ ?_
        · refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
          refine (natDegree_C_mul_le _ _).trans ((hdeg1 _).trans ?_)
          rw [Finset.card_erase_of_mem hp]
          omega
        · rcases Nat.eq_zero_or_pos m with hm | hm
          · simp [hE, hm]
          · refine natDegree_mul_le.trans ?_
            have hE1 : E.natDegree ≤ m - 1 := by
              refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
              refine (natDegree_C_mul_X_pow_le _ _).trans ?_
              have := Finset.mem_range.1 hn
              omega
            have := hdeg1 P
            omega
      omega
  -- the residues vanish
  have hd : ∀ p ∈ P, d p = 0 := by
    intro p hp
    have h1 : F.eval (t p) = d p * ∏ q ∈ P.erase p, (t q - t p) := by
      simp only [hF, eval_add, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [Finset.sum_eq_single_of_mem p hp, Finset.prod_eq_zero hp (sub_self _), mul_zero,
        add_zero]
      intro q _ hqp
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hqp, hp⟩) (sub_self _), mul_zero]
    rw [hF0, eval_zero] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun q hq => ?_)
    exact sub_ne_zero.2 fun hqp => (Finset.mem_erase.1 hq).1 (ht hqp)
  refine ⟨hd, fun n hn => ?_⟩
  -- the polynomial part vanishes
  have hprod : (∏ q ∈ P, (C (t q) - X)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun q _ hq => ?_
    have := congrArg (fun f : K[X] => f.coeff 1) hq
    simp at this
  have hE0 : E = 0 := by
    have h1 : F = E * ∏ q ∈ P, (C (t q) - X) := by
      rw [hF, Finset.sum_eq_zero, zero_add]
      intro p hp
      rw [hd p hp, C_0, zero_mul]
    rw [hF0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hprod
  have h2 := congrArg (fun f : K[X] => f.coeff n) hE0
  simp only [hE, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h2
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 hn)] at h2
  · simpa using h2
  · intro n' _ hn'
    simp [Ne.symm hn']

end KacMoody.FixedPoint
