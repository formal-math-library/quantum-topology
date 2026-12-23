/-
The core of a set of darts of a fat graph and the official core of a subgraph.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Core
import Canon.Published2.Graph.Core

/-!
# The core of a subgraph of a fat graph

The proofs on mapping classes take the core of a set of darts of a fat graph. It is the official
core of the subgraph with these oriented edges.

## Main results

* `Published2.Links.FatGraph.isCyclicallyReduced_iff`: the cyclically reduced closed edge paths.
* `Published2.Links.FatGraph.core_eq`: the cores.
-/

namespace Published2.Links.FatGraph

open FatGraphMap (graph isEdgePath_iff)

variable {G : Surface.FatGraph}

/-- A closed edge path is cyclically reduced exactly when it stays reduced if it is run through
twice, which is the condition in the proofs. -/
theorem isCyclicallyReduced_iff {l : List G.Dart} :
    Graph.IsCyclicallyReduced (graph G) l ↔ (∃ x, Graph.IsEdgePath (graph G) x l x) ∧
      G.IsReduced (l ++ l) := by
  refine and_congr_right fun _ => Iff.trans ?_ List.isChain_append.symm
  exact ⟨fun h => ⟨h.1, h.1, fun e' he' e he => h.2 e he e' he'⟩,
    fun h => ⟨h.1, fun e he e' he' => h.2.2 e' he' e he⟩⟩

/-- **The cores agree**, for every set `A` of darts of every fat graph. -/
theorem core_eq (A : Set G.Dart) : Graph.core (graph G) A = G.core A := by
  ext e
  constructor
  · rintro ⟨l, hl, hA, he⟩
    obtain ⟨⟨x, hx⟩, hr⟩ := isCyclicallyReduced_iff.1 hl
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective x
    exact ⟨u, l, isEdgePath_iff.1 hx, hr, hA, he⟩
  · rintro ⟨u, l, hu, hr, hA, he⟩
    exact ⟨l, isCyclicallyReduced_iff.2 ⟨⟨_, isEdgePath_iff.2 hu⟩, hr⟩, hA, he⟩

end Published2.Links.FatGraph
