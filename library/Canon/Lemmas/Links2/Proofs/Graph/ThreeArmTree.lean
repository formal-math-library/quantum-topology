/-
The trees with three arms and the adjacency of their labels.
-/
import Canon.Lemmas.Subfactor.ADE.ArmGraph
import Canon.Published2.ThreeArmTree

/-!
# The trees with three arms and the adjacency of their labels

The proofs write the edges of the trees with three arms as a relation between natural numbers, the
labels of the vertices. The length of the third arm does not occur in it.

## Main results

* `Published2.Links.Graph.armRel_iff_adj`: on the labels of one tree the relation is its adjacency.
* `Published2.Links.Graph.armRel_iff_exists_adj`: the relation as a whole.
-/

namespace Published2.Links.Graph

/-- Two vertices of the tree with arms of `p`, `q` and `r` edges are adjacent if and only if their
labels are in the relation of the proofs, for all `p`, `q` and `r`. -/
theorem armRel_iff_adj {p q r : ℕ} {i j : Fin (p + q + r + 1)} :
    Subfactor.ArmRel p q i j ↔ (ThreeArmTree.tree p q r).Adj i j := by
  rw [ThreeArmTree.tree, SimpleGraph.fromRel_adj, Subfactor.threeArmTree_adj,
    Subfactor.threeArmTree_adj]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Fin.ext_iff]
  exact ⟨fun h => ⟨fun e => by unfold Subfactor.ArmRel at h; omega, .inl h⟩,
    fun h => h.2.elim id .symm⟩

/-- The relation of the proofs is the adjacency of the trees whose first two arms have `p` and `q`
edges: two numbers are related if and only if they label adjacent vertices of such a tree. -/
theorem armRel_iff_exists_adj {p q i j : ℕ} : Subfactor.ArmRel p q i j ↔
    ∃ (r : ℕ) (hi : i < p + q + r + 1) (hj : j < p + q + r + 1),
      (ThreeArmTree.tree p q r).Adj ⟨i, hi⟩ ⟨j, hj⟩ :=
  ⟨fun h => ⟨i + j, by omega, by omega, armRel_iff_adj.1 h⟩, fun ⟨_, _, _, h⟩ => armRel_iff_adj.2 h⟩

end Published2.Links.Graph
