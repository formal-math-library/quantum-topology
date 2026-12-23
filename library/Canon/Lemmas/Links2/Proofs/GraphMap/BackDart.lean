/-
The dart before a dart on its boundary cycle, and the official boundary cycles.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Gluing.Sectors

/-!
# The dart before a dart on its boundary cycle

`Surface.FatGraph.backDart` goes one step back along the boundary cycles of a fat graph.
`Published2.Links.FatGraphMap.backDart_eq` identifies it, at every dart of every fat graph, with
the inverse of the official permutation `CombinatorialMap.facePerm` of the darts.
-/

namespace Published2.Links.FatGraphMap

/-- **The dart before a dart**: one step back along the boundary cycle is the inverse of the
official face permutation. -/
theorem backDart_eq {G : Surface.FatGraph} (d : G.Dart) :
    G.backDart d = (combinatorialMap G).facePerm.symm d :=
  (Equiv.eq_symm_apply _).2 (Surface.FatGraph.next_backDart d)

end Published2.Links.FatGraphMap
