import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Suspensions of diagrams

A suspension of a diagram in a stable ∞-category is a diagram of suspensions: a suspension square of
diagrams on `K` is a map from `K` to the suspension squares.

## Main results

* `InfinityCat.IsSuspension.exists_family`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C K : SSet.{u}}

/-- **A suspension of a diagram is a diagram of suspensions.** -/
theorem IsSuspension.exists_family (hC : IsStableCategory C) {x y : ((ihom K).obj C) _⦋0⦌}
    (h : IsSuspension _ x y) : ∃ σ : K ⟶ (suspensionDiagrams C : SSet.{u}),
      σ ≫ (suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex 0 0) = homOfVertex x ∧
      σ ≫ (suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex 1 1) = homOfVertex y := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (mem_suspensionDiagrams_iff F).1 hF
  have := (isStableCategory_ihom K hC).quasicategory
  let f : K ⟶ _ := flipHom (homOfVertex F)
  have hf : ∀ k, f.app _ k ∈ (suspensionDiagrams C).obj (op ⦋0⦌) := fun k => by
    rw [mem_suspensionDiagrams_iff, ← flipHom_comp_evalAt, flipHom_flipHom]
    exact ⟨⟨isZeroVertex_evalAt_app hC h₀₁ k,
      (isPushoutSquare_iff_evalAt hC _ (isZeroVertex_evalAt_app hC h₀₁)).1 hpo k⟩,
      isZeroVertex_evalAt_app hC h₁₀ k⟩
  let σ : K ⟶ (suspensionDiagrams C : SSet.{u}) := Subcomplex.lift f (range_le_fullSubcomplex _
    fun k => (vertex_mem_fullSubcomplex_iff_pred _ _).1 (hf k))
  have hσ : σ ≫ (suspensionDiagrams C).ι = f := Subcomplex.lift_ι _ _
  exact ⟨σ, by rw [reassoc_of% hσ]; exact flipHom_comp_evalAt _ _,
    by rw [reassoc_of% hσ]; exact flipHom_comp_evalAt _ _⟩

end InfinityCat
