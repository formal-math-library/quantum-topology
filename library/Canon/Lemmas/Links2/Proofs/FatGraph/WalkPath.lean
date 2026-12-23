import Canon.Lemmas.Links2.Proofs.FatGraph.WalkMap
import Canon.Lemmas.Surface.FatGraph.WalkPath

/-!
# The path of an edge path of a fat graph

The proofs make an edge path of a fat graph a path between two vertices in the space of the graph.
This is the official path along the edge path, for all edge paths of all fat graphs.

* `Published2.Links.FatGraph.map_toPath`: the comparison.
-/

namespace Published2.Links.FatGraph

open FatGraphMap Surface.FatGraph

variable {G : Surface.FatGraph} {u v : G.Dart} {l : List G.Dart}

/-- The start of a dart in the space of a fat graph is its source in the geometric realization. -/
theorem spaceHomeomorph_mk_zero (u : G.Dart) :
    spaceHomeomorph G (Space.mk u 0) =
      Graph.Realization.vertex (graph G) (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) u) := by
  rw [spaceHomeomorph_mk, Graph.Realization.edgePoint_zero, source_graph]

/-- **The paths along an edge path agree**: the homeomorphism of the space of a fat graph with the
geometric realization of the graph carries the path of the proofs along an edge path to the official
path along it. -/
theorem map_toPath (h : G.IsWalk u l v) :
    h.toPath.map (spaceHomeomorph G).continuous =
      (isEdgePath_iff.2 h).toPath.cast (spaceHomeomorph_mk_zero u) (spaceHomeomorph_mk_zero v) :=
  Path.ext (funext (spaceHomeomorph_toMap h))

end Published2.Links.FatGraph
