/-
Common bounds of three invertible operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Common bounds of invertible operators

Invertible operators over three pieces have a common bound, and necks between them which are long
for this bound.

## Main result

* `FurtherProofs.InstantonKnot.exists_common_bounds`
-/

namespace FurtherProofs.InstantonKnot

/-- **Common bounds** of three operators, and the lengths for which they are small.  Here `p` and
`q` are the constants of the necks. -/
theorem exists_common_bounds {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup X₂]
    [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup X₃]
    [NormedSpace ℝ X₃] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] {V₁ : X₁ →L[ℝ] Y₁}
    {V₂ : X₂ →L[ℝ] Y₂} {V₃ : X₃ →L[ℝ] Y₃} (i₁ : V₁.IsInvertible) (i₂ : V₂.IsInvertible)
    (i₃ : V₃.IsInvertible) (p q t : ℝ) : ∃ k R : ℝ, 4 ≤ k ∧ IsInvertibleBy V₁ (max k (2 * k ^ 3)) ∧
      IsInvertibleBy V₂ k ∧ IsInvertibleBy V₃ k ∧ ∀ (a : ℝ) {n : ℝ}, 0 ≤ a → R ≤ n →
        8 * p ≤ a + n / 2 - t ∧ 640 * k ^ 2 * p * q ≤ a + n / 2 - t ∧
          640 * (max k (2 * k ^ 3)) ^ 2 * p * q ≤ a + n / 2 - t := by
  obtain ⟨j₁, i₁⟩ := exists_isInvertibleBy i₁
  obtain ⟨j₂, i₂⟩ := exists_isInvertibleBy i₂
  obtain ⟨j₃, i₃⟩ := exists_isInvertibleBy i₃
  obtain ⟨k, h₀, h₁, h₂, h₃⟩ : ∃ k : ℝ, 4 ≤ k ∧ j₁ ≤ k ∧ j₂ ≤ k ∧ j₃ ≤ k :=
    ⟨max 4 (max j₁ (max j₂ j₃)), by simp⟩
  obtain ⟨m, m₁, m₂, m₃⟩ : ∃ m : ℝ, 8 * p ≤ m ∧ 640 * k ^ 2 * p * q ≤ m ∧
      640 * (max k (2 * k ^ 3)) ^ 2 * p * q ≤ m :=
    ⟨max (8 * p) (max _ _), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨k, 2 * (m + t), h₀, i₁.mono (h₁.trans (le_max_left _ _)), i₂.mono h₂, i₃.mono h₃,
    fun a n ha hn => ?_⟩
  have r : m ≤ a + n / 2 - t := by linarith
  exact ⟨m₁.trans r, m₂.trans r, m₃.trans r⟩

end FurtherProofs.InstantonKnot
