import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The slice over a vertex in the homotopy category

A vertex of the slice of a quasicategory over a vertex `x` has a structure morphism to `x` in the
homotopy category, edges of the slice commute with these morphisms, and every commutative
triangle over `x` of the homotopy category comes from an edge of the slice.

## Main results

* `InfinityCat.altSliceOver.structureHom`, `InfinityCat.altSliceOver.map_comp_structureHom`.
* `InfinityCat.altSliceOver.exists_edge_of_structureHom`: triangles are edges of the slice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.altSliceOver

variable {W : SSet.{u}} (x : W _⦋0⦌)

/-- The structure edge of a vertex of the slice. -/
def structureEdge (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    SSet.Edge ((forget (yonedaEquiv.symm x)).app _ s) x :=
  (homotopyEdge (cocone x) s).ofEq (by rw [ι₀_cocone])
    (by rw [ι₁_cocone]; exact const_app_vertex x s)

/-- The structure morphism of a vertex of the slice. -/
abbrev structureHom (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    homotopyObj ((forget (yonedaEquiv.symm x)).app _ s) ⟶ homotopyObj x :=
  homotopyHom (structureEdge x s)

/-- The structure edge of the vertex of an edge is that edge. -/
theorem structureEdge_coneVertex (ε : W _⦋1⦌) (hε : W.δ 0 ε = x) :
    (structureEdge x (coneVertex x ε hε)).edge = ε :=
  cocone_app_coneVertex x ε hε

variable [Quasicategory W]

/-- Edges of the slice commute with the structure morphisms. -/
theorem map_comp_structureHom {s s' : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌}
    (E : SSet.Edge s s') :
    homotopyHom (E.map (forget (yonedaEquiv.symm x))) ≫ structureHom x s' = structureHom x s := by
  have e₀ : ∀ z, (ι₀ ≫ cocone x).app (op ⦋0⦌) z = (forget (yonedaEquiv.symm x)).app _ z :=
    fun z => by rw [ι₀_cocone]
  have e₁ : ∀ z, (ι₁ ≫ cocone x).app (op ⦋0⦌) z = x :=
    fun z => by rw [ι₁_cocone]; exact const_app_vertex x z
  have up : Nonempty (SSet.Edge.CompStruct (E.map (forget (yonedaEquiv.symm x)))
      (structureEdge x s') ((homotopyDiagonal (cocone x) E).ofEq (e₀ s) (e₁ s'))) :=
    ⟨(homotopyUpper (cocone x) E).ofEq
      (f₀₁ := E.map (forget (yonedaEquiv.symm x))) (f₁₂ := structureEdge x s')
      (f₀₂ := (homotopyDiagonal (cocone x) E).ofEq (e₀ s) (e₁ s'))
      (by rw [Edge.map_edge, Edge.map_edge, ι₀_cocone]) rfl rfl⟩
  have low : Nonempty (SSet.Edge.CompStruct (structureEdge x s) (SSet.Edge.id x)
      ((homotopyDiagonal (cocone x) E).ofEq (e₀ s) (e₁ s'))) :=
    ⟨(homotopyLower (cocone x) E).ofEq
      (f₀₁ := structureEdge x s) (f₁₂ := SSet.Edge.id x)
      (f₀₂ := (homotopyDiagonal (cocone x) E).ofEq (e₀ s) (e₁ s'))
      rfl (by rw [Edge.map_edge, ι₁_cocone]; exact congrArg (fun h => W.map h x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) rfl⟩
  obtain ⟨u⟩ := up
  obtain ⟨l⟩ := low
  exact (Truncated.HomotopyCategory.homMk_comp_homMk u.toTruncated).trans
    ((Truncated.HomotopyCategory.homMk_comp_homMk l.toTruncated).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))

/-- A triangle over `x` in the homotopy category is the image of an edge of the slice out of the
vertex of its long side. -/
theorem exists_edge_of_structureHom {s' : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌}
    {z : W _⦋0⦌} (e : SSet.Edge z x) (g : SSet.Edge z ((forget (yonedaEquiv.symm x)).app _ s'))
    (h : homotopyHom g ≫ structureHom x s' = homotopyHom e) :
    ∃ E : SSet.Edge (coneVertex x e.edge e.tgt_eq) s',
      (E.map (forget (yonedaEquiv.symm x))).edge = g.edge := by
  obtain ⟨θ⟩ := (TwoCells.nonempty_compStruct_iff g (structureEdge x s') e).2 h
  obtain ⟨h', hs'⟩ := exists_eq_coneVertex x s'
  have hθ : W.δ 0 (W.δ 0 θ.simplex) = x := by rw [θ.d₀]; exact (structureEdge x s').tgt_eq
  refine ⟨SSet.Edge.mk (coneEdge x θ.simplex hθ) ?_ ?_, ?_⟩
  · rw [δ_one_coneEdge x θ.simplex hθ (by rw [θ.d₁]; exact e.tgt_eq)]
    exact coneVertex_congr θ.d₁ _ _
  · rw [δ_zero_coneEdge x θ.simplex hθ]
    exact (coneVertex_congr θ.d₀ _ (structureEdge x s').tgt_eq).trans hs'.symm
  · exact (forget_app_coneEdge x θ.simplex hθ).trans θ.d₂

end InfinityCat.altSliceOver

end
