import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.CoveringTree

/-!
# Reduced sequences of darts of a fat graph

`Surface.FatGraph.ReducedWord` is the type of the finite sequences of darts of a fat graph without
backtracking. They are the sequences of oriented edges of the underlying graph that are officially
reduced. Those that are edge paths are the official reduced edge paths.
-/

namespace Published2.Links.FatGraph

open FatGraphMap (graph isEdgePath_iff)

/-- **The reduced sequences of darts** are the officially reduced sequences of oriented edges. -/
def reducedWordEquiv (G : Surface.FatGraph) :
    G.ReducedWord ≃ {p : List G.Dart // Graph.IsReduced (graph G) p} :=
  Equiv.refl _

/-- The equivalence keeps the sequence. -/
theorem coe_reducedWordEquiv {G : Surface.FatGraph} (s : G.ReducedWord) :
    (reducedWordEquiv G s : List G.Dart) = s.1 :=
  rfl

/-- The official reduced edge paths from the vertex of `u` to the vertex of `v` are the reduced
sequences of darts that run from `u` to `v`. -/
theorem isEdgePath_and_isReduced_iff {G : Surface.FatGraph} {u v : G.Dart} {p : List G.Dart} :
    (Graph.IsEdgePath (graph G) (Quotient.mk _ u) p (Quotient.mk _ v) ∧
      Graph.IsReduced (graph G) p) ↔ ∃ s : G.ReducedWord, s.1 = p ∧ G.IsWalk u s.1 v := by
  rw [isEdgePath_iff]
  exact ⟨fun h => ⟨⟨p, h.2⟩, rfl, h.1⟩, by rintro ⟨s, rfl, h⟩; exact ⟨h, s.2⟩⟩

end Published2.Links.FatGraph
