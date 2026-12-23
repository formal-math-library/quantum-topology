/-
The maps of spaces given by maps of fat graphs.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.WalkMap
import Canon.Published2.GraphRealization.Map

/-!
# The continuous map of a map of fat graphs

A map of fat graphs is a continuous map of the graphs, which runs along every dart at constant speed
through the image of the dart. The proofs and the official definition mean the same continuous map.

## Main results

* `Published2.Links.FatGraph.spaceHomeomorph_spaceFun`: the image of every point.
* `Published2.Links.FatGraph.isSpaceMap_iff`: the continuous map that belongs to a map of fat
  graphs.
-/

open unitInterval

namespace Published2.Links.FatGraph

open FatGraphMap Surface.FatGraph

variable {G H : Surface.FatGraph}

/-- **The maps of spaces agree**: the image of a point of a dart in the proofs is its official
image. -/
theorem spaceHomeomorph_spaceFun (g : WalkMap G H) (d : G.Dart) (t : I) :
    spaceHomeomorph H (g.spaceFun (d, t)) =
      (graphMap g).realize (spaceHomeomorph G (Space.mk d t)) := by
  refine (spaceHomeomorph_pathPoint (g.isWalk d) _).trans ?_
  show _ = Graph.motion _ ((graphMap g).onVertex ((graph G).source d)) _ _
  rw [source_graph]
  rfl

/-- **Continuous maps of maps of fat graphs agree**: in the proofs a continuous map belongs to a map
of fat graphs exactly when it is the official one. -/
theorem isSpaceMap_iff {g : WalkMap G H} {f : C(G.Space, H.Space)} :
    g.IsSpaceMap f ↔ ∀ x, spaceHomeomorph H (f x) = (graphMap g).realize (spaceHomeomorph G x) := by
  refine ⟨fun h x => ?_, fun h d t => ?_⟩
  · obtain ⟨⟨d, t⟩, rfl⟩ := Quot.exists_rep x
    exact (congrArg _ (h d t)).trans (spaceHomeomorph_spaceFun g d t)
  · exact (spaceHomeomorph H).injective ((h _).trans (spaceHomeomorph_spaceFun g d t).symm)

end Published2.Links.FatGraph
