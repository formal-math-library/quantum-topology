/-
The reference category of the fusion categories of the even orthogonal Lie algebras.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedRules
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination

/-!
# The reference category of type D

At the parameters of a fusion category whose simple objects are labelled by weights of type `D`
there is a category labelled by the completed orthogonal label set.

* `TubaWenzl.hasModel_completed`: for `q ^ 2` of order `2 n + M - 2` and `r = q ^ (2 n - 1)`.
-/

open FurtherTheory.AssociatedFusion KazhdanWenzl

namespace TubaWenzl

universe v u

variable {n M : ℕ} {P : Param ℂ}

/-- The number `q - q⁻¹` is not zero for a primitive root `q ^ 2` of order at least two. -/
private theorem sub_inv_ne_zero {l : ℕ} (hl : 2 ≤ l) (hq : IsPrimitiveRoot ((P.q : ℂ) ^ 2) l) :
    (P.q : ℂ) - (P.q : ℂ)⁻¹ ≠ 0 := fun h =>
  hq.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) (by
    rw [pow_one, sq]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ P.q.ne_zero)

/-- The parameters of type `D` are parameters of the orthogonal label set. -/
theorem isFusionParameter_typeD (hn : 2 ≤ n) (hM : 3 ≤ M)
    (hq : IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * n + M - 2))
    (hr : (P.r : ℂ) = (P.q : ℂ) ^ (2 * n - 1)) :
    IsFusionParameter (labelSet true true (2 * n) M) P.q P.r := by
  have hprod : (P.r : ℂ) * (P.q : ℂ) ^ (M - 1) = (P.q : ℂ) ^ (2 * n + M - 2) := by
    rw [hr, ← pow_add]
    congr 1
    omega
  refine ⟨2 * n + M - 2, 2 * n, M, hq, ?_, .inl ⟨labelSet_true_true _ _,
    ⟨by omega, by omega, .inl hr⟩, ⟨by omega, by omega, ?_⟩⟩⟩
  · rw [P.skein, mul_div_cancel_left₀ _ (sub_inv_ne_zero (by omega) hq), sub_add_cancel]
    exact P.d_ne
  · rcases pow_eq_or hq with h | h <;> rw [h] at hprod
    · refine .inr ⟨?_, by rw [inv_eq_of_mul_eq_one_right hprod]⟩
      by_contra hM'
      have := pow_eq_neg_one hq (by omega) (by grind)
      rw [h] at this
      norm_num at this
    · refine .inl ?_
      rw [← inv_neg, inv_eq_of_mul_eq_one_right (by rw [neg_mul, hprod, neg_neg])]

/-- **The reference category of type `D`**: a category labelled by the completed orthogonal label
set whose power tower has the given parameters. -/
theorem hasModel_completed (hn : 2 ≤ n) (hM : 3 ≤ M)
    (hq : IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * n + M - 2))
    (hr : (P.r : ℂ) = (P.q : ℂ) ^ (2 * n - 1)) :
    HasModel.{v, u} (completedLabels (2 * n) M) P := by
  have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) (N := 2 * n) (M := M)
    (by omega) hM
  have hfam : familyValue true (2 * n) (P.q : ℂ) = P.r := by simp [familyValue, hr]
  obtain ⟨P', h₁, h₂, hP⟩ := exists_hasModel_completed.{v, u} (hasCompletedRules h3) h3 P.q
    (hfam ▸ isFusionParameter_typeD hn hM hq hr)
  obtain rfl : P' = P := by
    refine Param.eq_of_values (Units.ext h₁) (Units.ext (h₂.trans hfam)) ?_
    have := P'.skein
    rw [h₁, h₂, hfam, P.skein] at this
    exact (sub_left_inj.1 (mul_left_cancel₀ (sub_inv_ne_zero (by omega) hq) this)).symm
  exact hP

end TubaWenzl
