/-
One bound for the coordinates of the sheets of the models.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SidePatch

/-!
# The scale of the models

The linear coordinates in which the disc, the triple line and the cone on the tetrahedron are seen
from their sheets are finitely many, so one number bounds them and their inverses.

## Main definitions

* `HandleCalculus.LineField.modelScale`: such a bound.

## Main results

* `HandleCalculus.LineField.exists_scaled_sheets`: the sheets within the bound.
-/

open Set SpineModel

noncomputable section

namespace HandleCalculus.LineField

/-- A number bounds the coordinates of all sheets of all models. -/
theorem exists_modelScale : ∃ M : ℝ, 1 ≤ M ∧
    ∀ m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ))),
      ∃ (κ : Fin 3) (n : ℕ) (T : Fin n → (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ),
        (∀ i x, ‖T i x‖ < 1 → (T i x ∈ m ↔ x ∈ sideModel κ)) ∧
          (∀ p ∈ m, ‖p‖ < 1 → ∃ i u, sideFun κ u = 0 ∧ p = T i ![u.re, u.im, 0]) ∧
            ∀ i x, ‖T i x‖ ≤ M * ‖x‖ ∧ ‖(T i).symm x‖ ≤ M * ‖x‖ := by
  have h : ∀ m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ))), ∃ M : ℝ, 1 ≤ M ∧
      ∃ (κ : Fin 3) (n : ℕ) (T : Fin n → (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ),
        (∀ i x, ‖T i x‖ < 1 → (T i x ∈ m ↔ x ∈ sideModel κ)) ∧
          (∀ p ∈ m, ‖p‖ < 1 → ∃ i u, sideFun κ u = 0 ∧ p = T i ![u.re, u.im, 0]) ∧
            ∀ i x, ‖T i x‖ ≤ M * ‖x‖ ∧ ‖(T i).symm x‖ ≤ M * ‖x‖ := by
    intro m hm
    obtain ⟨κ, n, T, hT, hcov⟩ := exists_model_sheets hm
    let c : Fin n → ℝ := fun i => ‖(T i).toLinearMap.toContinuousLinearMap‖ +
      ‖(T i).symm.toLinearMap.toContinuousLinearMap‖
    have hc : ∀ i, 0 ≤ c i := fun i => by positivity
    refine ⟨1 + ∑ i, c i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc i), κ, n, T, hT,
      hcov, fun i x => ?_⟩
    have hle : c i ≤ 1 + ∑ j, c j := by
      linarith [Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)]
    have h1 := (T i).toLinearMap.toContinuousLinearMap.le_opNorm x
    have h2 := (T i).symm.toLinearMap.toContinuousLinearMap.le_opNorm x
    constructor
    · refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (norm_nonneg x))
      exact le_add_of_nonneg_right (norm_nonneg _)
    · refine h2.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (norm_nonneg x))
      exact le_add_of_nonneg_left (norm_nonneg _)
  choose! M hM κ n T h1 h2 h3 using h
  refine ⟨max (M disc) (max (M tripleLine) (M vertexCone)),
    (hM disc (by simp)).trans (le_max_left _ _), fun m hm => ⟨κ m, n m, T m, h1 m hm, h2 m hm,
      fun i x => ?_⟩⟩
  have hle : M m ≤ max (M disc) (max (M tripleLine) (M vertexCone)) := by
    rcases hm with rfl | rfl | rfl <;> simp
  exact ⟨(h3 m hm i x).1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg x)),
    (h3 m hm i x).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg x))⟩

/-- A bound for the coordinates of the sheets of the models. -/
def modelScale : ℝ :=
  exists_modelScale.choose

/-- The bound is at least one. -/
theorem one_le_modelScale : 1 ≤ modelScale :=
  exists_modelScale.choose_spec.1

/-- The sheets of a model within the bound. -/
theorem exists_scaled_sheets {m : Set (Fin 3 → ℝ)}
    (hm : m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ)))) :
    ∃ (κ : Fin 3) (n : ℕ) (T : Fin n → (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ),
      (∀ i x, ‖T i x‖ < 1 → (T i x ∈ m ↔ x ∈ sideModel κ)) ∧
        (∀ p ∈ m, ‖p‖ < 1 → ∃ i u, sideFun κ u = 0 ∧ p = T i ![u.re, u.im, 0]) ∧
          ∀ i x, ‖T i x‖ ≤ modelScale * ‖x‖ ∧ ‖(T i).symm x‖ ≤ modelScale * ‖x‖ :=
  exists_modelScale.choose_spec.2 m hm

end HandleCalculus.LineField

end
