import Canon.Other.Proofs.Lemmas.Combinatorics.OptimalCut
import Canon.Published2.NestedSets.Basic

/-!
# Nested cuts

`Canon.OptimalCut.IsNested` says in terms of inclusions when two cuts of a graph are nested. The
official `Published2.NestedSets.IsNested` says that one of the four corners is empty.
-/

open Set

namespace Published2.Links.NestedCuts

/-- **Nested cuts agree**: two sets of vertices are disjoint, comparable or cover all vertices
exactly if one of their four corners is empty. -/
theorem isNested_iff {V : Type*} {A B : Set V} :
    Canon.OptimalCut.IsNested A B ↔ Published2.NestedSets.IsNested A B := by
  rw [Canon.OptimalCut.IsNested, Published2.NestedSets.IsNested, disjoint_iff_inter_eq_empty,
    sdiff_eq_empty, sdiff_eq_empty, compl_empty_iff]

end Published2.Links.NestedCuts
