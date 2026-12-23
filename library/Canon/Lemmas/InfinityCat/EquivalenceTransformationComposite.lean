import Canon.Lemmas.InfinityCat.EquivalenceTransformationLift

/-!
# Lifting composites of transformations along equivalences

Two transformations that compose from the image of one map to the image of another are, up to
homotopy at each vertex, the image of one transformation along an equivalence.

## Main results

* `InfinityCat.IsEquivalence.exists_lift_transformation_comp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk)

namespace InfinityCat

variable {M N K : SSet.{u}} {F : M ⟶ N}

/-- **Composites of transformations lift along equivalences**, vertex by vertex in the homotopy
category. -/
theorem IsEquivalence.exists_lift_transformation_comp [Quasicategory N] (hF : IsEquivalence F)
    {a b : K ⟶ M} {L : K ⟶ N}
    (θ : K ⊗ Δ[1] ⟶ N) (θ₀ : ι₀ ≫ θ = a ≫ F) (θ₁ : ι₁ ≫ θ = L)
    (H : K ⊗ Δ[1] ⟶ N) (h₀ : ι₀ ≫ H = L) (h₁ : ι₁ ≫ H = b ≫ F) :
    ∃ (J : K ⊗ Δ[1] ⟶ M) (j₀ : ι₀ ≫ J = a) (j₁ : ι₁ ≫ J = b), ∀ z,
      homMk ((MapEdge.component J j₀ j₁ z).map F).toTruncated =
        homMk (MapEdge.component θ θ₀ θ₁ z).toTruncated ≫
          homMk (MapEdge.component H h₀ h₁ z).toTruncated := by
  obtain ⟨c, c₀, c₁, hc⟩ :=
    MapEdge.exists_cls_eq (MapEdge.cls θ θ₀ θ₁ ≫ MapEdge.cls H h₀ h₁)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ :=
    (MapEdge.cls_comp_cls_iff θ H c θ₀ θ₁ h₀ h₁ c₀ c₁).1 hc.symm
  obtain ⟨J, j₀, j₁, hJ⟩ := hF.exists_lift_transformation c c₀ c₁
  refine ⟨J, j₀, j₁, fun z => (hJ z).trans ?_⟩
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := θ₀) (a₁ := θ₁) (b₀ := h₀) (b₁ := h₁)
    (c₀ := c₀) (c₁ := c₁) hσ₂ hσ₀ hσ₁ z
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).symm

end InfinityCat
