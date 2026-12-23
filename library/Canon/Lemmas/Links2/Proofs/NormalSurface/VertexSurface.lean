import Canon.Lemmas.Links2.Proofs.NormalSurface.VertexSolution
import Canon.Published2.NormalSurface.VertexSurface

/-!
# Vertex surfaces

A vertex surface of the proofs is a surface with a vector of disc numbers that is a vertex solution.
The official vertex surfaces are the normal surfaces whose normal coordinates are such a vector.  In
a triangulated 3-manifold the two notions agree on the locally bicollared subsets.

## Main results

* `Published2.Links.NormalSurface.isVertexSurface_iff`
-/

open TriangulationB

namespace Published2.Links.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M} {S : Set M}

/-- The normal coordinates of a normal surface of the proofs are the official ones. -/
theorem coordinates_eq {v : T.NormalDiscType → ℕ} (h : T.IsNormalSurfaceWithCoordinates S v) :
    _root_.NormalSurface.coordinates (Triangulation.equiv T) S =
      fun i => (v (Triangulation.discType T i) : ℤ) :=
  funext fun ⟨s, k⟩ => congrArg Nat.cast
    ((pieces_of_toOther (T := Triangulation.equiv T) (e := Homeomorph.refl M) h s).2.2 k)

/-- **Vertex surfaces agree.** A subset of a triangulated space is a vertex surface of the proofs
exactly when the space is a 3-manifold with boundary and the subset is an official vertex surface
that is locally bicollared. -/
theorem isVertexSurface_iff : T.IsVertexSurface S ↔
    Canon.IsTopologicalManifoldWithBoundary 3 M ∧ Canon.IsLocallyBicollared S ∧
      NormalSurface.IsVertexSurface (Triangulation.equiv T) S := by
  constructor
  · rintro ⟨v, hv, -, hray⟩
    obtain ⟨hM, hb, hS⟩ := Triangulation.isNormalSurface_iff.1 ⟨v, hv⟩
    exact ⟨hM, hb, hS, coordinates_eq hv ▸ spansExtremeRay_iff.1 hray⟩
  · rintro ⟨hM, hb, hS, hray⟩
    have hv := Triangulation.isNormalSurfaceWithCoordinates_normalCoord hM hb hS
    exact ⟨_, hv, ⟨S, hv⟩, spansExtremeRay_iff.2 (coordinates_eq hv ▸ hray)⟩

end Published2.Links.NormalSurface
