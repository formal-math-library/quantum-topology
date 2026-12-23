/-
The corners at an ideal vertex: the type used in the proofs and the official set of spikes.
-/
import Canon.Lemmas.Skein.Centre.VertexLoop.VertexArcs
import Canon.Published2.Triangulation.Spike

/-!
# The corners at an ideal vertex are its spikes

The chords of the normal curve around an ideal vertex `v` are indexed by the corners of the faces at
`v`, `Surface.IdealTriangulation.VertexCorner`. These corners are the elements of the official set
of the spikes at `v`, `Published2.Triangulation.spikes`.

## Main results

* `Published2.Links.IdealTriangulation.vertexCornerEquiv`: the corners at `v` are its spikes.
-/

namespace Published2.Links.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)
  (v : T.Vertex)

/-- The corners at the ideal vertex `v` that the proofs use are the official spikes at `v`: a corner
corresponds to the spike with the same face and the same number. -/
def vertexCornerEquiv : T.VertexCorner v ≃ Published2.Triangulation.spikes T v :=
  Equiv.refl _

/-- Corresponding corners and spikes have the same face and the same number. -/
@[simp] theorem coe_vertexCornerEquiv (p : T.VertexCorner v) :
    (vertexCornerEquiv T v p : F × Fin 3) = p := rfl

end Published2.Links.IdealTriangulation
