/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.Descent

/-!
# From local cochains to values on vertices

Let a singular cochain of degree three bound a cochain `μ i` on each member `U i` of a cover, let
`μ j - μ i` bound a cochain `ν i j` on the overlaps, and let the alternating sum of these be the
coboundary of a function `l i j k` on the triple overlaps.  Then on small simplices the cochain is,
up to a coboundary, the alternating sum of the functions `l` at the vertices.

## Main results

* `Supplements.exists_cochain_of_zigzag`
-/

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Supplements

/-- **From local cochains to values on vertices**, in degree three.  The members of the cover `U`
are numbered by the points of the space, and a set of `𝒲` lies in the members of all its points. -/
theorem exists_cochain_of_zigzag {X : Type} [TopologicalSpace X] {U : X → Set X} {𝒲 : Set (Set X)}
    (hU : ∀ W ∈ 𝒲, ∀ x ∈ W, W ⊆ U x) {ω : singularCochain X ℤ 3}
    (μ : X → C(stdSimplex ℝ (Fin 3), X) → ℤ) (ν : X → X → C(stdSimplex ℝ (Fin 2), X) → ℤ)
    (l : X → X → X → X → ℤ)
    (hμ : ∀ i (σ : C(stdSimplex ℝ (Fin 4), X)), (∀ t, σ t ∈ U i) →
      ω (ofMap σ) = ∑ k : Fin 4, (-1 : ℤ) ^ (k : ℕ) • μ i (σ.comp (simplexFace k)))
    (hν : ∀ i j (σ : C(stdSimplex ℝ (Fin 3), X)), (∀ t, σ t ∈ U i) → (∀ t, σ t ∈ U j) →
      μ j σ - μ i σ = ∑ k : Fin 3, (-1 : ℤ) ^ (k : ℕ) • ν i j (σ.comp (simplexFace k)))
    (hl : ∀ i j k (σ : C(stdSimplex ℝ (Fin 2), X)), (∀ t, σ t ∈ U i) → (∀ t, σ t ∈ U j) →
      (∀ t, σ t ∈ U k) → ν i j σ + ν j k σ - ν i k σ =
        l i j k (σ (stdSimplex.vertex 1)) - l i j k (σ (stdSimplex.vertex 0))) :
    ∃ ψ : singularCochain X ℤ 2, ∀ σ : C(stdSimplex ℝ (Fin 4), X), (∃ W ∈ 𝒲, ∀ t, σ t ∈ W) →
      ∀ x₀ x₁ x₂ x₃, σ (stdSimplex.vertex 0) = x₀ → σ (stdSimplex.vertex 1) = x₁ →
        σ (stdSimplex.vertex 2) = x₂ → σ (stdSimplex.vertex 3) = x₃ →
        ω (ofMap σ) - singularCoboundary ℤ X ℤ 2 ψ (ofMap σ) =
          l x₁ x₂ x₃ x₃ - l x₀ x₂ x₃ x₃ + l x₀ x₁ x₃ x₃ - l x₀ x₁ x₂ x₃ := by
  let f : C(stdSimplex ℝ (Fin 3), X) → ℤ := fun τ =>
    μ (τ (stdSimplex.vertex 0)) τ +
      ν (τ (stdSimplex.vertex 0)) (τ (stdSimplex.vertex 1)) (τ.comp (simplexFace 0)) -
      l (τ (stdSimplex.vertex 0)) (τ (stdSimplex.vertex 1)) (τ (stdSimplex.vertex 2))
        (τ (stdSimplex.vertex 2))
  refine ⟨fun τ => f (toMap τ), ?_⟩
  rintro σ ⟨W, hW, hσ⟩ x₀ x₁ x₂ x₃ h₀ h₁ h₂ h₃
  have e : singularCoboundary ℤ X ℤ 2 (fun τ => f (toMap τ)) (ofMap σ) =
    ∑ k : Fin 4, (-1 : ℤ) ^ (k : ℕ) • f (σ.comp (simplexFace k)) := rfl
  have hx₀ : ∀ t, σ t ∈ U x₀ := fun t => hU W hW _ (h₀ ▸ hσ _) (hσ t)
  have hx₁ : ∀ t, σ t ∈ U x₁ := fun t => hU W hW _ (h₁ ▸ hσ _) (hσ t)
  have hx₂ : ∀ t, σ t ∈ U x₂ := fun t => hU W hW _ (h₂ ▸ hσ _) (hσ t)
  have a₀ : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 ∧ (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 ∧ (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 := by decide
  have b₀ : (0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2 := by decide
  have d : ∀ k : Fin 3, (σ.comp (simplexFace k.succ)).comp (simplexFace 0) =
      (σ.comp (simplexFace 0)).comp (simplexFace k) := fun k => ContinuousMap.ext fun t =>
    congrArg σ (simplexFace_simplexFace (Fin.zero_le k) t).symm
  have d₁ := d 0
  have d₂ := d 1
  have d₃ := d 2
  change (σ.comp (simplexFace 1)).comp _ = _ at d₁
  change (σ.comp (simplexFace 2)).comp _ = _ at d₂
  change (σ.comp (simplexFace 3)).comp _ = _ at d₃
  have m₀ := hμ x₀ σ hx₀
  have n₀ := hν x₀ x₁ (σ.comp (simplexFace 0)) (fun t => hx₀ _) fun t => hx₁ _
  have p₀ := hl x₀ x₁ x₂ ((σ.comp (simplexFace 0)).comp (simplexFace 0)) (fun t => hx₀ _)
    (fun t => hx₁ _) fun t => hx₂ _
  rw [m₀, e]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, f, ContinuousMap.comp_apply, simplexFace_vertex,
    a₀, b₀, h₀, h₁, h₂, h₃, d₁, d₂, d₃] at m₀ n₀ p₀ ⊢
  norm_num [ContinuousMap.comp_assoc] at n₀ p₀ ⊢
  linarith

end Supplements
