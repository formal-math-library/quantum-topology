import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Real polynomials of degree at most two

## Main results

* `FurtherProofs.CassonInequality.exists_bilin_eval_eq`
-/

open MvPolynomial

namespace FurtherProofs.CassonInequality

variable {ι : Type*}

/-- A real polynomial of degree at most two is the sum of a quadratic form, a linear one and a
constant. -/
theorem exists_bilin_eval_eq {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ 2) :
    ∃ (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ v w, B v w = B w v) ∧ ∀ v, eval v p = B v v + L v + c := by
  have hmono : ∀ d ∈ p.support, ∃ (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ v w, B v w = B w v) ∧
        ∀ v, eval v (monomial d (p.coeff d)) = B v v + L v + c := by
    intro d hd
    have h2 := (le_totalDegree hd).trans hp
    set r := p.coeff d
    interval_cases h : d.sum fun _ e => e
    · refine ⟨0, 0, r, fun _ _ => rfl, fun v => ?_⟩
      have : d = 0 := by
        have := (Finsupp.degree_eq_zero_iff d).1 h
        exact this
      simp [this]
    · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 h
      refine ⟨0, r • LinearMap.proj i, 0, fun _ _ => rfl, fun v => ?_⟩
      simp [eval_monomial]
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! hc
        rw [Finsupp.ext (g := 0) hc] at h
        simp at h
      obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single i 1 + e :=
        ⟨d - Finsupp.single i 1, (add_tsub_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h
      obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff e).1 (by omega)
      let B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun v w => r / 2 * (v i * w j + w i * v j))
          (fun _ _ _ => by simp only [Pi.add_apply]; ring)
          (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ => by simp only [Pi.add_apply]; ring)
          (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      refine ⟨B, 0, 0, fun v w => ?_, fun v => ?_⟩
      · simp only [B, LinearMap.mk₂_apply]
        ring
      · rw [eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
        simp only [B, LinearMap.mk₂_apply, Finsupp.prod_single_index, pow_zero, pow_one,
          LinearMap.zero_apply]
        ring
  choose! B L c hB h using hmono
  refine ⟨∑ d ∈ p.support, B d, ∑ d ∈ p.support, L d, ∑ d ∈ p.support, c d, fun v w => ?_,
    fun v => ?_⟩
  · simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun d hd => hB d hd v w
  · conv_lhs => rw [p.as_sum, map_sum]
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd => h d hd v

end FurtherProofs.CassonInequality
