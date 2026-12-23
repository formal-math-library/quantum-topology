import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory

/-!
# The morphism from a colimit to the vertex of a cocone

In an ∞-category a cocone on the diagram of a colimit cocone is the colimit cocone followed by a
morphism out of the colimit, up to homotopy, and it is a colimit cocone exactly when this morphism
is invertible.

## Main definitions

* `FurtherNotions.GluedExcision.IsFollowedBy h u c`: the cocone `h` followed by `u` is the cocone `c`.

## Main results

* `FurtherNotions.GluedExcision.exists_isFollowedBy`
* `FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace FurtherNotions.GluedExcision

variable {K C : SSet.{u}} {x z : C _⦋0⦌}

/-- The cocone `h` with vertex `x`, *followed by* the morphism `u` from `x` to `z`, is the cocone
`c` with vertex `z`: there is a homotopy under the diagram, a map out of the product of the index
with the triangle `Δ[2]` whose three sides are `h`, `u` and `c`. -/
def IsFollowedBy (h : K ⊗ Δ[1] ⟶ C) (u : Edge x z) (c : K ⊗ Δ[1] ⟶ C) : Prop :=
  ∃ σ : K ⊗ Δ[2] ⟶ C, (K ◁ stdSimplex.δ 2) ≫ σ = h ∧
    (K ◁ stdSimplex.δ 0) ≫ σ = constEdge K u ∧ (K ◁ stdSimplex.δ 1) ≫ σ = c

variable [Quasicategory C] {h c : K ⊗ Δ[1] ⟶ C} (hh : IsColimitCocone h x)
  (h₀ : ι₀ ≫ c = ι₀ ≫ h) (h₁ : ι₁ ≫ c = SSet.const z)

include hh h₀ h₁

/-- A cocone on the diagram of a colimit cocone is the colimit cocone followed by a morphism. -/
theorem exists_isFollowedBy : ∃ u : Edge x z, IsFollowedBy h u c := by
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (MapEdge.cls c h₀ h₁)
  exact ⟨u, (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu⟩

/-- A cocone that is a colimit cocone followed by a morphism is a colimit cocone exactly when the
morphism is invertible. -/
theorem isColimitCocone_iff_isInvertibleEdge {u : Edge x z} (hu : IsFollowedBy h u c) :
    IsColimitCocone c z ↔ IsInvertibleEdge u := by
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl hh.1 h₀ h₁ u
    ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 hu)
  exact (hh.iff_isInvertibleEdge hh.1 h₀ h₁ e).trans
    ⟨isInvertibleEdge_of_edge_eq he, isInvertibleEdge_of_edge_eq he.symm⟩

end FurtherNotions.GluedExcision
