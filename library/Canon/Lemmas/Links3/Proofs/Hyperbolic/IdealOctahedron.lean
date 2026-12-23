/-
The vertices of the ideal octahedron of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell
import Canon.Published3.Hyperbolic.IdealOctahedron

/-!
# The vertices of the ideal octahedron of the Picard group

## Main results

* `Published3.Links.octahedronVertices_eq`: the set of the six points `∞`, `0`, `1`, `i`, `1 + i`
  and `(1 + i) / 2` is the official set of vertices of a regular ideal octahedron.
-/

namespace Published3.Links

/-- **The vertices agree.** The two sets list the same six points in different orders. -/
theorem octahedronVertices_eq :
    Hyperbolic.Picard.octahedronVertices = Published3.Hyperbolic.idealOctahedronVertices := by
  rw [Hyperbolic.Picard.octahedronVertices, Published3.Hyperbolic.idealOctahedronVertices,
    Set.insert_comm ((Complex.I : ℂ) : OnePoint ℂ)]

end Published3.Links
