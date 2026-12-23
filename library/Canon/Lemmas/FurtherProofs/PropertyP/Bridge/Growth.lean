/-
Sequences of numbers which are finite sums of exponentials, and their growth.
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange

/-!
# Linear forms on polynomials with finitely many eigenvalues

A number which depends on how often some commuting operators are inserted is a linear form on
polynomials in these operators.  If each operator is annihilated by a polynomial with simple roots,
the form only depends on the values of a polynomial at the joint eigenvalues.  The absolute value of
the largest eigenvalue which contributes is the growth of the numbers.

## Main definitions

* `FurtherProofs.PropertyP.HasGrowth r u`: the sequence grows at least like the powers of `r`.

## Main results

* `FurtherProofs.PropertyP.map_eq_of_eval_eq`: the form only depends on the values.
* `FurtherProofs.PropertyP.hasGrowth_iff`: growth and eigenvalues.
-/

open Filter Finset Asymptotics

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A linear form on polynomials which is annihilated by polynomials with simple roots** only
depends on the values at the joint roots. -/
theorem map_eq_of_eval_eq {κ : Type*} [Finite κ] {S : κ → Finset ℂ} (hS : ∀ i, (S i).Nonempty)
    (φ : MvPolynomial κ ℂ →ₗ[ℂ] ℂ)
    (hφ : ∀ i p, φ ((∏ r ∈ S i, (MvPolynomial.X i - MvPolynomial.C r)) * p) = 0)
    {p q : MvPolynomial κ ℂ}
    (h : ∀ x : κ → ℂ, (∀ i, x i ∈ S i) → MvPolynomial.eval x p = MvPolynomial.eval x q) :
    φ p = φ q := by
  obtain ⟨l, -, hl⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination S hS
    (p - q) fun x hx => by rw [map_sub, h x hx, sub_self]
  rw [← sub_eq_zero, ← map_sub, hl, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finset.sum_eq_zero fun i _ => (congrArg φ (mul_comm _ _)).trans (hφ i (l i))

/-- The sequence is not bounded by a multiple of the powers of a number less than `r`. -/
def HasGrowth (r : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < r → ¬u =O[atTop] fun n => s ^ n

theorem HasGrowth.const_mul {r : ℝ} {u : ℕ → ℂ} (h : HasGrowth r u) {c : ℂ} (hc : c ≠ 0) :
    HasGrowth r fun n => c * u n := fun s hs hsr h' =>
  h s hs hsr (by simpa [hc] using h'.const_mul_left c⁻¹)

section Polynomial

open Polynomial

variable {S : Finset ℂ} (φ : ℂ[X] →ₗ[ℂ] ℂ) (hφ : ∀ p, φ ((∏ r ∈ S, (X - C r)) * p) = 0)

include hφ

/-- A linear form which is annihilated by a polynomial with simple roots, as a sum over the
roots. -/
theorem map_eq_sum (p : ℂ[X]) : φ p = ∑ l ∈ S, p.eval l * φ (Lagrange.basis S id l) := by
  have h : (∏ r ∈ S, (X - C r)) ∣ p - ∑ l ∈ S, C (p.eval l) * Lagrange.basis S id l := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 hab).isUnit) fun a ha => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_finsetSum, Finset.sum_eq_single a]
    · have h1 := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ))
        (Function.injective_id.injOn) ha
      rw [id_eq] at h1
      rw [eval_mul, eval_C, h1, mul_one, sub_self]
    · intro b _ hb
      have h1 := Lagrange.eval_basis_of_ne (s := S) (v := (id : ℂ → ℂ)) hb ha
      rw [id_eq] at h1
      rw [eval_mul, h1, mul_zero]
    · exact fun h => absurd ha h
  obtain ⟨q, hq⟩ := h
  have h1 := hφ q
  rw [← hq, map_sub, sub_eq_zero] at h1
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [C_mul', map_smul, smul_eq_mul]

/-- **Growth and eigenvalues**: the numbers `φ (X ^ n)` grow like the powers of `r` if and only if
an eigenvalue of absolute value at least `r` contributes. -/
theorem hasGrowth_iff {r : ℝ} (hr : 0 < r) : HasGrowth r (fun n => φ (X ^ n)) ↔
    ∃ l ∈ S, r ≤ ‖l‖ ∧ φ (Lagrange.basis S id l) ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨l, hl, hlr, hl0⟩ s hs hsr h => ?_⟩
  · by_contra! h0
    -- the largest absolute value of the other eigenvalues
    obtain ⟨s, hs, hsr, hS⟩ : ∃ s, 0 ≤ s ∧ s < r ∧ ∀ l ∈ S, ‖l‖ < r → ‖l‖ ≤ s := by
      rcases (S.filter fun l => ‖l‖ < r).eq_empty_or_nonempty with he | hne
      · exact ⟨0, le_rfl, hr, fun l hl hlr => absurd (mem_filter.2 ⟨hl, hlr⟩) (he ▸ notMem_empty l)⟩
      · obtain ⟨m, hm, hmax⟩ := exists_max_image _ (fun l : ℂ => ‖l‖) hne
        exact ⟨‖m‖, norm_nonneg m, (mem_filter.1 hm).2,
          fun l hl hlr => hmax l (mem_filter.2 ⟨hl, hlr⟩)⟩
    refine h s hs hsr ?_
    simp only [map_eq_sum φ hφ (X ^ _)]
    refine IsBigO.fun_sum fun l hl => ?_
    rcases lt_or_ge ‖l‖ r with hlr | hlr
    · refine IsBigO.of_bound ‖φ (Lagrange.basis S id l)‖ (Eventually.of_forall fun n => ?_)
      rw [norm_mul, mul_comm, eval_pow, eval_X, norm_pow, norm_pow, Real.norm_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg l) (hS l hl hlr) n)
        (norm_nonneg _)
    · simp only [h0 l hl hlr, mul_zero]
      exact isBigO_zero _ _
  · -- isolate the eigenvalue
    have hlt : s < ‖l‖ := hsr.trans_le hlr
    have h1 : ∀ n, φ (Lagrange.basis S id l * X ^ n) = l ^ n * φ (Lagrange.basis S id l) := by
      intro n
      rw [map_eq_sum φ hφ, Finset.sum_eq_single l]
      · rw [eval_mul, eval_pow, eval_X]
        have h1 := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ))
          (Function.injective_id.injOn) hl
        rw [id_eq] at h1
        rw [h1, one_mul]
      · intro b hb hbl
        have h1 := Lagrange.eval_basis_of_ne (s := S) (v := (id : ℂ → ℂ)) hbl.symm hb
        rw [id_eq] at h1
        rw [eval_mul, h1, zero_mul, zero_mul]
      · exact fun h => absurd hl h
    have h2 : ∀ k, (fun n => φ (X ^ (n + k))) =O[atTop] fun n => s ^ n := fun k =>
      (h.comp_tendsto (tendsto_add_atTop_nat k)).trans
        (IsBigO.of_bound (s ^ k) (Eventually.of_forall fun n => by
          rw [Function.comp_apply, pow_add, norm_mul, mul_comm,
            Real.norm_of_nonneg (pow_nonneg hs k)]))
    have h3 : (fun n => φ (Lagrange.basis S id l * X ^ n)) =O[atTop] fun n => s ^ n := by
      have h4 : ∀ n, φ (Lagrange.basis S id l * X ^ n) =
          ∑ k ∈ (Lagrange.basis S id l).support, (Lagrange.basis S id l).coeff k *
            φ (X ^ (n + k)) := by
        intro n
        conv_lhs => rw [(Lagrange.basis S id l).as_sum_support_C_mul_X_pow, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [mul_assoc, ← pow_add, add_comm, C_mul', map_smul, smul_eq_mul]
      simp only [h4]
      exact IsBigO.fun_sum fun k _ => (h2 k).const_mul_left _
    have h5 : (fun n : ℕ => l ^ n) =O[atTop] fun n => s ^ n := by
      refine (h3.const_mul_left (φ (Lagrange.basis S id l))⁻¹).congr_left fun n => ?_
      rw [h1, mul_comm (l ^ n), inv_mul_cancel_left₀ hl0]
    have h6 : (fun n : ℕ => ‖l‖ ^ n) =O[atTop] fun n => s ^ n :=
      (h5.norm_left).congr_left fun n => norm_pow l n
    have h7 := h6.trans_isLittleO (isLittleO_pow_pow_of_lt_left hs hlt)
    exact isLittleO_irrefl (Frequently.of_forall fun n =>
      (pow_pos (hs.trans_lt hlt) n).ne') h7

end Polynomial

end FurtherProofs.PropertyP
