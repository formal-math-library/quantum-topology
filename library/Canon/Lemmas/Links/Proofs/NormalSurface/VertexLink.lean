import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurfaces.LinkSurface

/-!
# The vertex-linking surface at level three quarters

In a space glued from tetrahedra, `NormalSurfaces.linkSet` is the set of the points that have the
barycentric coordinate `3 / 4` at a corner at a given vertex. It is a vertex-linking surface
`TetrahedralGluing.IsVertexLink` of that vertex, and every vertex-linking surface of the vertex is
normally isotopic to it. A point that is no vertex has no vertex-linking surface, and the set is
empty there.

## Main results

* `Published.Links.VertexLink.isVertexLink_linkSet_iff`: the set is the link of a vertex.
* `Published.Links.VertexLink.isNormallyIsotopic_linkSet`: it is the only one up to normal isotopy.
-/

open NormalSurfaces TetrahedralGluing

namespace Published.Links.VertexLink

variable {τ : Type} (g : TetrahedralGluing τ) (v : g.space)

/-- The set `NormalSurfaces.linkSet` of the points at level `3 / 4` in the corners at a point `v` is
a vertex-linking surface `TetrahedralGluing.IsVertexLink` of `v` exactly when `v` is a vertex. -/
theorem isVertexLink_linkSet_iff :
    g.IsVertexLink v (linkSet g v) ↔ ∃ t a, g.vertex t a = v := by
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨t, a, rfl⟩
  exact isVertexLink_linkSet g t a

variable {g v}

/-- Every vertex-linking surface `TetrahedralGluing.IsVertexLink` of a vertex is normally isotopic
to the set `NormalSurfaces.linkSet` of the points at level `3 / 4` in the corners at that vertex. -/
theorem isNormallyIsotopic_linkSet {S : Set g.space} (h : g.IsVertexLink v S) :
    g.IsNormallyIsotopic (linkSet g v) S :=
  ((isVertexLink_linkSet_iff g v).2 h.1).hasPieceCoordinates.isNormallyIsotopic
    h.hasPieceCoordinates

/-- At a point that is no vertex the set `NormalSurfaces.linkSet` is empty. -/
theorem linkSet_eq_empty (h : ¬ ∃ t a, g.vertex t a = v) : linkSet g v = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨t, x⟩ hx
  obtain ⟨a, ha, -⟩ := (mem_tetrahedronPart_linkSet g (t := t) (x := x)).1 hx
  exact h ⟨t, a, ha⟩

end Published.Links.VertexLink
