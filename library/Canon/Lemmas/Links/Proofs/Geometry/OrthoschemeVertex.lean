import Canon.Lemmas.Geometry.OrthoschemeComplex
import Canon.Published.Geometry.OrthoschemeVertex

/-!
# The vertices of an orthoscheme complex

An orthoscheme complex has a vertex for each element of the poset. Two definitions of this point,
`Geometry.OrthoschemeComplex.vertex` and `Published.Geometry.orthoschemeVertex`, are the same.
-/

namespace Published.Links.OrthoschemeVertex

variable {V : Type*}

/-- **The vertices of an orthoscheme complex agree**: the points
`Geometry.OrthoschemeComplex.vertex` and `Published.Geometry.orthoschemeVertex` of an element `v`
are equal, for every complex `K` and all ranks. -/
theorem vertex_eq (K : AbstractSimplicialComplex V) (rank : V → ℤ) (v : V) :
    _root_.Geometry.OrthoschemeComplex.vertex K rank v =
      Published.Geometry.orthoschemeVertex K rank v := rfl

end Published.Links.OrthoschemeVertex
