import Canon.Lemmas.Skein.Closure.Pattern

/-!
# Boundary sides and boundary edges of an ideal triangulation

The proofs speak of the boundary sides of a family of ideal triangles with labelled sides: the
sides whose label no other side carries. The official ideal triangulations of surfaces have
boundary edges: the edges that are a side exactly once. For every ideal triangulation the two agree:
`boundarySideEquiv` sends a boundary side to the edge on which it lies.
-/

namespace Published2.Links.IdealTriangulation

open Surface Surface.IdealRealization

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E)

/-- A side of a face of an ideal triangulation is a boundary side, as the proofs call it, exactly if
the edge on which it lies is a boundary edge of the triangulation. -/
theorem isBoundarySide_iff (f : F) (k : Fin 3) :
    IsBoundarySide T.side f k ↔ T.IsBoundaryEdge (T.side f k) :=
  ⟨fun h => ⟨(f, k), rfl, h⟩, fun h _ hp => h.unique hp rfl⟩

/-- **The boundary sides are the boundary edges.** For every ideal triangulation of a surface the
boundary sides of its labelling, the notion of the proofs, correspond to the boundary edges of the
triangulation: every boundary side lies on one boundary edge, and every boundary edge carries one
boundary side. -/
noncomputable def boundarySideEquiv : BoundarySide T.side ≃ {e : E // T.IsBoundaryEdge e} :=
  Equiv.ofBijective (fun p => ⟨T.side p.1.1 p.1.2, (isBoundarySide_iff T p.1.1 p.1.2).1 p.2⟩)
    ⟨fun p q h => Subtype.ext (q.2 p.1 (congrArg Subtype.val h)), fun ⟨e, he⟩ => by
      obtain ⟨p, hp, -⟩ := id he
      subst hp
      exact ⟨⟨p, (isBoundarySide_iff T p.1 p.2).2 he⟩, rfl⟩⟩

/-- A boundary side corresponds to the edge on which it lies. -/
@[simp]
theorem coe_boundarySideEquiv (p : BoundarySide T.side) :
    (boundarySideEquiv T p : E) = T.side p.1.1 p.1.2 :=
  rfl

end Published2.Links.IdealTriangulation
