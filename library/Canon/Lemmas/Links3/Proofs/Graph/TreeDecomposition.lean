/-
Tree decompositions of simple graphs and of multigraphs.
-/
import Canon.Graph.Treewidth
import Canon.Lemmas.GroupTheory.CoxeterExtension.Tree
import Mathlib.Combinatorics.Graph.Simple

/-!
# Tree decompositions, twice

`CoxeterExtension.IsTreeDecomposition T D S` says that the sets `S v` of vertices of the simple
graph `D`, attached to the vertices `v` of the tree `T`, form a tree decomposition. If these sets
are finite, it is an official tree decomposition of `D`, read as one of Mathlib's multigraphs.

## Main results

* `Published3.Links.TreeDecomposition.isTreeDecomposition_iff`
-/

namespace Published3.Links.TreeDecomposition

open SimpleGraph

variable {V F : Type*}

/-- A set of vertices of a tree induces a connected subgraph if and only if it contains, with two
vertices, the path between them. -/
theorem preconnected_induce_iff {T : SimpleGraph V} (hT : T.IsTree) (W : Set V) :
    (T.induce W).Preconnected ↔
      ∀ {u v} (p : T.Walk u v), p.IsPath → u ∈ W → v ∈ W → ∀ w ∈ p.support, w ∈ W := by
  classical
  constructor
  · intro h u v p hp hu hv w hw
    obtain ⟨q, hq⟩ := (h ⟨u, hu⟩ ⟨v, hv⟩).exists_isPath
    have hs : ∀ w ∈ (q.map (Embedding.induce W).toHom).support, w ∈ W := fun w hw => by
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact x.2
    have hpq : p = q.map (Embedding.induce W).toHom := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hq.map Subtype.val_injective⟩)
    exact hs w (hpq ▸ hw)
  · intro h u v
    obtain ⟨p, hp⟩ := (hT.connected.preconnected u v).exists_isPath
    exact ⟨p.induce W fun w hw => h p hp u.2 v.2 w hw⟩

/-- **Tree decompositions**: finite sets of vertices of a simple graph, attached to the vertices of
a graph `T`, form a tree decomposition in the sense of `CoxeterExtension.IsTreeDecomposition` if and
only if `T` and these sets are the tree and the bags of an official tree decomposition. -/
theorem isTreeDecomposition_iff (T : SimpleGraph V) (D : SimpleGraph F) (S : V → Finset F) :
    CoxeterExtension.IsTreeDecomposition T D (fun v => (S v : Set F)) ↔
      ∃ t : (Graph.ofSimpleGraph D).TreeDecomposition V, t.tree = T ∧ t.bag = S := by
  constructor
  · intro h
    refine ⟨⟨T, h.isTree, S, fun _ => Set.subset_univ _, fun x _ => h.exists_mem x, ?_, fun x =>
      (preconnected_induce_iff h.isTree _).2 fun p hp hu hv => h.mem_of_mem_path p hp hu hv⟩,
      rfl, rfl⟩
    rintro e x y ⟨rfl, he⟩
    exact h.exists_mem_of_adj he
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨t.isTree, fun x => t.exists_mem_bag x (Set.mem_univ x),
      fun h => t.exists_bag_of_isLink (e := s(_, _)) ⟨rfl, h⟩,
      fun p hp hu hv => (preconnected_induce_iff t.isTree _).1 (t.preconnected _) p hp hu hv⟩

end Published3.Links.TreeDecomposition
