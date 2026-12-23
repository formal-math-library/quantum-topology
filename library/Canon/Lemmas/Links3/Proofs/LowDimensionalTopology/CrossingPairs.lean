/-
The edges across a flat disc are the edges that a normal disc crosses.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.DiscSplit
import Canon.Published3.NormalSurface.CrossedEdges

/-!
# The edges across a normal disc

The edges of a tetrahedron across the flat discs of a type are the ones that the library lists for
the normal discs of this type.

## Main results

* `Published3.Links.CrossingPairs.crossedEdges_eq`: the two lists of edges agree.
-/

namespace Published3.Links.CrossingPairs

/-- The edges that a normal disc crosses are the edges across the flat discs of its type. -/
theorem crossedEdges_eq : ∀ k : Fin 7, crossedEdges k = LowDimensionalTopology.Tower.crossingPairs k := by
  decide +kernel

end Published3.Links.CrossingPairs
