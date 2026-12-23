import Canon.Lemmas.Links2.Proofs.FatGraph.Space
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Published2.GraphRealization.EdgePath

/-!
# The motion along an edge path of a fat graph

The proofs run through an edge path of a fat graph at constant speed, in the space of the graph.
This is the official path along the edge path, in the geometric realization of the graph.

* `Published2.Links.FatGraph.spaceHomeomorph_toMap`: the comparison.
-/

namespace Published2.Links.FatGraph

open FatGraphMap Surface.FatGraph

variable {G : Surface.FatGraph} {u v : G.Dart} {l : List G.Dart}

/-- The motions along an edge path that take a unit of time for every edge agree. -/
theorem spaceHomeomorph_pathPoint (h : G.IsWalk u l v) (s : ℝ) :
    spaceHomeomorph G (G.pathPoint u l s) = Graph.motion (graph G) (Quotient.mk _ u) l s := by
  induction l generalizing u s with
  | nil =>
    rw [pathPoint_nil, spaceHomeomorph_mk, Graph.Realization.edgePoint_zero, source_graph]
    rfl
  | cons a l ih =>
    rcases le_or_gt s 1 with hs | hs
    · rw [h.pathPoint_cons_of_le hs, Graph.motion, if_pos hs]
      rfl
    · rw [h.pathPoint_cons_of_ge hs.le, Graph.motion, if_neg hs.not_ge, ih h.2]
      rfl

/-- **The path along an edge path.** Under the homeomorphism of the space of a fat graph with the
geometric realization of the graph, the map of the unit interval that the proofs attach to an edge
path of the fat graph is the official path along this edge path. -/
theorem spaceHomeomorph_toMap (h : G.IsWalk u l v) (t : unitInterval) :
    spaceHomeomorph G (h.toMap t) = (isEdgePath_iff.2 h).toPath t :=
  spaceHomeomorph_pathPoint h _

end Published2.Links.FatGraph
