import Canon.Lemmas.Surface.FatGraph.EulerCount
import Canon.Published2.RibbonGraph.Permutations

/-!
# The vertices of fat graphs

The vertices of a fat graph of the proofs are the cycles of its rotation. These are the official
vertices of the ribbon graph with this rotation, as soon as there is a dart; the official graph
without darts has one isolated vertex, the fat graph without darts has none.

## Main results

* `Published2.Links.FatGraph.vertexEquiv`: the vertices of the two kinds correspond.
* `Published2.Links.FatGraph.vertexEquiv_tail`: so do the vertices at which a dart starts.
* `Published2.Links.FatGraph.natCard_vertex_of_isEmpty`: the numbers of vertices without darts.
-/

namespace Published2.Links.FatGraph

variable (G : Surface.FatGraph)

/-- Without darts the fat graph has no vertex, and the official ribbon graph has one. -/
theorem natCard_vertex_of_isEmpty [IsEmpty G.Dart] :
    Nat.card G.Vertex = 0 ∧ Nat.card (RibbonGraph.Vertex G.σ) = 1 := by
  have h : IsEmpty G.Vertex := ⟨Quotient.ind isEmptyElim⟩
  have : Unique (PLift (IsEmpty G.Dart)) := ⟨⟨⟨‹_›⟩⟩, fun _ => rfl⟩
  exact ⟨Nat.card_eq_zero.2 (.inl h), (Nat.card_congr (Equiv.emptySum _ _)).trans Nat.card_unique⟩

variable [Nonempty G.Dart]

/-- For every fat graph with a dart, the vertices are the official vertices of the ribbon graph with
the same rotation. -/
def vertexEquiv : G.Vertex ≃ RibbonGraph.Vertex G.σ :=
  have : IsEmpty (PLift (IsEmpty G.Dart)) := ⟨fun h => not_isEmpty_of_nonempty G.Dart h.down⟩
  (Equiv.sumEmpty _ _).symm

/-- The vertex at which a dart starts is the official vertex of the dart. -/
theorem vertexEquiv_tail (d : G.Dart) :
    vertexEquiv G (G.tail d) = RibbonGraph.vertexOf G.σ d :=
  rfl

end Published2.Links.FatGraph
