/-
The action of the operators of the quantum torus on series in two variables.
-/
import Canon.GukovManolescu.Expansion
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# Operators of the quantum torus on two-variable series

The operators `∑ a_{ij} x̂^i ŷ^j` act on series in powers of `x^{1/2}`: the letter `x̂` multiplies a
series by `x`, and `ŷ` substitutes `q x` for `x`.  These rules determine the action.

## Main results

* `GukovManolescu.eq_operatorAction_iff`: the rules that determine the action.
* `GukovManolescu.finsum_operatorAction`: the action on the values at `x = q^n`.
* `GukovManolescu.operatorAction_eq_zero_iff`: all the recurrence polynomials of a function kill the
  same series.
-/

open Polynomial
open scoped LaurentPolynomial

namespace GukovManolescu

/-- Additive statements on operators need a proof only for the terms `a x̂^i ŷ^j`. -/
private theorem induction_terms {p : ℚ[T;T⁻¹][X][X] → Prop} (α : ℚ[T;T⁻¹][X][X])
    (add : ∀ α β, p α → p β → p (α + β)) (term : ∀ j i r, p (monomial j (monomial i r))) : p α :=
  Polynomial.induction_on' α add fun j a => Polynomial.induction_on' a
    (fun a b ha hb => by rw [map_add]; exact add _ _ ha hb) (term j)

/-- `operatorAction` is **the action of the operators** `∑ a_{ij} x̂^i ŷ^j` on series in powers of
`x^{1/2}`: it is additive in the operator, `1` acts as the identity, a scalar on the left multiplies
the series, `x̂` on the left multiplies it by `x`, and `ŷ` on the right first substitutes `q x` for
`x`, which takes `x^{k/2}` to `q^{k/2} x^{k/2}`.  No other action has these properties. -/
theorem eq_operatorAction_iff
    {A : ℚ[T;T⁻¹][X][X] → (ℤ → HahnSeries ℚ ℚ) → ℤ → HahnSeries ℚ ℚ} :
    A = operatorAction ↔ (∀ α β φ k, A (α + β) φ k = A α φ k + A β φ k) ∧ (∀ φ, A 1 φ = φ) ∧
      (∀ r α φ k, A (C (C r) * α) φ k = halfPowerSeries r * A α φ k) ∧
      (∀ α φ k, A (C X * α) φ k = A α φ (k - 2)) ∧
      ∀ α φ, A (α * X) φ = A α fun k => HahnSeries.single ((k : ℚ) / 2) (1 : ℚ) * φ k := by
  have hadd (α β φ k) : operatorAction (α + β) φ k =
      operatorAction α φ k + operatorAction β φ k := by
    refine (sum_add_index α β _ (fun j => by simp) fun j a b => ?_)
    exact sum_add_index a b _ (fun i => by simp) fun i r s => by rw [map_add, add_mul, add_mul]
  have hterm (j i r φ k) : operatorAction (monomial j (monomial i r)) φ k = halfPowerSeries r *
      HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) * φ (k - 2 * i) := by
    rw [operatorAction, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
  constructor
  · rintro rfl
    refine ⟨hadd, fun φ => ?_, fun r α φ k => ?_, fun α φ k => ?_, fun α φ => funext fun k => ?_⟩
    · have h := fun k => hterm 0 0 1 φ k
      simp only [monomial_zero_left, map_one] at h
      exact funext fun k => (h k).trans (by simp)
    · induction α using induction_terms with
      | add α β hα hβ => rw [mul_add, hadd, hadd, hα, hβ, mul_add]
      | term j i s =>
        rw [C_mul_monomial, C_mul_monomial, hterm, hterm, map_mul, mul_assoc, mul_assoc, mul_assoc]
    · induction α using induction_terms with
      | add α β hα hβ => rw [mul_add, hadd, hadd, hα, hβ]
      | term j i s =>
        rw [C_mul_monomial, X_mul_monomial, hterm, hterm]
        push_cast
        ring_nf
    · induction α using induction_terms with
      | add α β hα hβ => rw [add_mul, hadd, hadd, hα, hβ]
      | term j i s =>
        rw [monomial_mul_X, hterm, hterm, ← mul_assoc, mul_assoc _ (HahnSeries.single _ _)
          (HahnSeries.single _ _), HahnSeries.single_mul_single]
        push_cast
        ring_nf
  · rintro ⟨h1, h2, h3, h4, h5⟩
    funext α φ k
    induction α using induction_terms with
    | add α β hα hβ => rw [h1, hadd, hα, hβ]
    | term j i r =>
      have hx (β : ℚ[T;T⁻¹][X][X]) (k : ℤ) : A (C X ^ i * β) φ k = A β φ (k - 2 * i) := by
        induction i generalizing k with
        | zero => simp
        | succ i ih => rw [pow_succ', mul_assoc, h4, ih]; push_cast; ring_nf
      have hy (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
          A (X ^ j) φ k = HahnSeries.single ((j : ℚ) * k / 2) (1 : ℚ) * φ k := by
        induction j generalizing φ with
        | zero => simp [h2]
        | succ j ih =>
          rw [pow_succ, h5, ih, ← mul_assoc, HahnSeries.single_mul_single]
          push_cast
          ring_nf
      rw [hterm, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, mul_assoc, h3,
        hx, hy, mul_assoc]
      push_cast
      rfl

/-- **At `x = q^n` the operators act as the quantum torus acts on functions of `n`**: `x̂`
multiplies by `q^n` and `ŷ` is the shift `f(n) ↦ f(n + 1)`.  The series has finitely many terms
here. -/
theorem finsum_operatorAction {t : (HahnSeries ℚ ℚ)ˣ}
    (ht : (t : HahnSeries ℚ ℚ) = HahnSeries.single (1 / 2) 1) (α : ℚ[T;T⁻¹][X][X])
    {φ : ℤ → HahnSeries ℚ ℚ} (hφ : φ.support.Finite) (n : ℤ) :
    ∑ᶠ k : ℤ, HahnSeries.single ((k * n : ℚ) / 2) (1 : ℚ) * operatorAction α φ k =
      QHolonomic.torusAction t
        (QHolonomic.polynomialOperator t (α.map (mapRingHom halfPowerSeries)))
        (fun n => ∑ᶠ k : ℤ, HahnSeries.single ((k * n : ℚ) / 2) (1 : ℚ) * φ k) n := by
  have hq : ((t ^ (2 * n) : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) = HahnSeries.single (n : ℚ) 1 := by
    rw [Units.val_zpow_eq_zpow_val, ht, zpow_mul, zpow_ofNat, HahnSeries.single_pow]
    cases n with
    | ofNat n => simp [HahnSeries.single_pow]
    | negSucc n =>
      rw [zpow_negSucc, HahnSeries.single_pow, HahnSeries.inv_single]
      simp [Int.negSucc_eq]
  rw [← QHolonomic.polyOp_eq_polynomialOperator, QHolonomic.torusAction_polyOp, hq]
  obtain ⟨hadd, -⟩ := eq_operatorAction_iff.1 rfl
  refine (?_ : (operatorAction α φ).support.Finite ∧ _).2
  induction α using induction_terms with
  | add α β hα hβ =>
    rw [Polynomial.map_add, sum_add_index _ _ _ (by simp) (by simp [add_mul]), ← hα.2, ← hβ.2,
      ← finsum_add_distrib (hα.1.subset (Function.support_mul_subset_right _ _))
        (hβ.1.subset (Function.support_mul_subset_right _ _))]
    refine ⟨(hα.1.union hβ.1).subset ?_, by simp only [hadd, mul_add]⟩
    rw [show operatorAction (α + β) φ = operatorAction α φ + operatorAction β φ from
      funext (hadd α β φ)]
    exact Function.support_add _ _
  | term j i r =>
    have h (k) : operatorAction (monomial j (monomial i r)) φ k = halfPowerSeries r *
        HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) * φ (k - 2 * i) := by
      rw [operatorAction, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
    refine ⟨(hφ.preimage (sub_left_injective (b := (2 * i : ℤ))).injOn).subset fun k hk hk' =>
      hk ((h k).trans (by simp [hk'])), ?_⟩
    rw [map_monomial, sum_monomial_index _ _ (by simp), coe_mapRingHom, map_monomial, eval_monomial,
      ← finsum_comp_equiv (Equiv.addRight (2 * i : ℤ)), mul_finsum]
    refine finsum_congr fun k => ?_
    have h2 : HahnSeries.single (((k + 2 * i : ℤ) * n : ℚ) / 2) (1 : ℚ) *
        HahnSeries.single ((j : ℚ) * ((k + 2 * i : ℤ) - 2 * i) / 2) 1 =
        HahnSeries.single (n : ℚ) 1 ^ i * HahnSeries.single ((k * (n + j : ℤ) : ℚ) / 2) 1 := by
      simp only [HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow]
      congr 2
      push_cast
      ring
    rw [h, Equiv.coe_addRight, add_sub_cancel_right]
    linear_combination (halfPowerSeries r * φ k) * h2

/-- **The recurrence polynomials of a function kill the same series**, as they differ by units of
`ℚ[T, T⁻¹]` only. -/
theorem operatorAction_eq_zero_iff {t : ℚ[T;T⁻¹]ˣ} {J : ℤ → ℚ[T;T⁻¹]} {α β : ℚ[T;T⁻¹][X][X]}
    (hα : QHolonomic.IsRecurrencePolynomial t J α) (hβ : QHolonomic.IsRecurrencePolynomial t J β)
    (φ : ℤ → HahnSeries ℚ ℚ) :
    (∀ k, operatorAction α φ k = 0) ↔ ∀ k, operatorAction β φ k = 0 := by
  have h {α β : ℚ[T;T⁻¹][X][X]} (hα : QHolonomic.IsRecurrencePolynomial t J α)
      (hβ : QHolonomic.IsRecurrencePolynomial t J β) (h : ∀ k, operatorAction α φ k = 0) (k : ℤ) :
      operatorAction β φ k = 0 := by
    obtain ⟨u, rfl⟩ := hα.exists_unit_mul_laurent hβ
    rw [(eq_operatorAction_iff.1 rfl).2.2.1, h, mul_zero]
  exact ⟨h hα hβ, h hβ hα⟩

end GukovManolescu
