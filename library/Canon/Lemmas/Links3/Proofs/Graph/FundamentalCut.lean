import Canon.Lemmas.Graph.FundamentalCutCycle
import Canon.Published3.Graph.FundamentalCut

/-!
# Fundamental cuts and fundamental cycles

The proofs describe the cut of an edge of a spanning tree by `Graph.crossingCut` and the cycle of an
edge outside it by `Graph.exchangeCycle`.  They are the official fundamental cut and the official
fundamental cycle.
-/

open scoped Graph

namespace Published3.Links.FundamentalCut

variable {α β : Type*} {G T : Graph α β} {e : β}

/-- The fundamental cuts are the same. -/
theorem crossingCut_eq : G.crossingCut T e = SpanningTree.fundamentalCut G T e :=
  rfl

/-- The fundamental cycles of an edge outside a spanning tree are the same. -/
theorem exchangeCycle_eq (hT : T.IsSpanningTree G) (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    G.exchangeCycle T e = SpanningTree.fundamentalCycle G T e := by
  ext f
  have h := Graph.mem_fundCycle_iff (f := f) hT he heT
  rw [Set.union_singleton] at h
  rw [Graph.exchangeCycle, SpanningTree.fundamentalCycle, Set.union_singleton]
  exact ⟨fun hf => ⟨(h.2 hf).1.1, (h.2 hf).1.2, hf⟩, fun hf => hf.2.2⟩

end Published3.Links.FundamentalCut
