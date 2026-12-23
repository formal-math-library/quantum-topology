import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# Vertex links

The proofs construct a closed normal surface of triangles around a cusp. It is the vertex link of
that cusp in the official sense, and there is no other one.

## Main statements

* `Published2.Links.ThreeDIndex.isVertexLink_iff_eq_cuspLink`
-/

namespace Published2.Links.ThreeDIndex

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A closed normal surface is the official vertex link of a cusp exactly when it is the link of
that cusp in the proofs, in every ideal triangulation. -/
theorem isVertexLink_iff_eq_cuspLink (S : T.NormalSurface) (h : T.Cusp) :
    S.IsVertexLink h ↔ S = GluedTetrahedra.NormalSurface.cuspLink h :=
  ⟨fun hS => GluedTetrahedra.NormalSurface.ext (funext fun t => funext fun a => hS.1 t a)
    (funext fun t => funext fun j => hS.2 t j), fun hS => hS ▸ ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end Published2.Links.ThreeDIndex
