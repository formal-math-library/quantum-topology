import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory

/-!
# Moving the vertex of a colimit cocone

An invertible edge out of the vertex of a colimit cocone in a quasicategory gives a colimit
cocone under the same diagram with the end of the edge as vertex.

## Main results

* `InfinityCat.IsColimitCocone.exists_of_invertible_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls)

variable {K C : SSet.{u}} [Quasicategory C]

/-- **The vertex of a colimit cocone moves along invertible edges.** -/
theorem IsColimitCocone.exists_of_invertible_edge {h : K ⊗ Δ[1] ⟶ C} {x y : C _⦋0⦌}
    (hh : IsColimitCocone h x) (u : Edge x y) (hu : IsInvertibleEdge u) :
    ∃ c : K ⊗ Δ[1] ⟶ C, ι₀ ≫ c = ι₀ ≫ h ∧ IsColimitCocone c y := by
  obtain ⟨h₁, -⟩ := id hh
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls h rfl h₁ ≫ constCls K u)
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ u hc.symm
  refine ⟨c, c₀, (hh.iff_isInvertibleEdge h₁ c₀ c₁ e).2 ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := u) he.symm hu

end InfinityCat
