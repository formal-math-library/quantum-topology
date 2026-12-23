/-
Walks on the half-line.
-/
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Walks on the half-line

The half-line is the graph on the natural numbers whose edges join each number to the next one. Its
walks from the end are the paths of the ballot problem. The proofs count them by a recursion, here
they are counted as walks of the graph.

## Main result

* `Published2.Links.Graph.encard_walk_hasse_nat`.
-/

open SimpleGraph

namespace Published2.Links.Graph

/-- The walks of length `j` from a vertex to the end of the half-line are as many as the proofs'
recursion says. -/
private theorem encard_walk_to_zero : ∀ j i : ℕ,
    {w : (hasse ℕ).Walk i 0 | w.length = j}.encard = Subfactor.stemWalk j i
  | 0, 0 => by
    rw [Walk.setOfPred_length_eq_zero, Set.encard_singleton]
    rfl
  | 0, i + 1 => by
    rw [Walk.setOfPred_length_eq_zero_of_ne _ i.succ_ne_zero, Set.encard_empty]
    rfl
  | j + 1, 0 => by
    have h : (hasse ℕ).Adj 0 1 := by simp
    have e : {w : (hasse ℕ).Walk 0 0 | w.length = j + 1} =
        Walk.cons h '' {w : (hasse ℕ).Walk 1 0 | w.length = j} := by
      rw [Walk.setOfPred_length_eq_add_one]
      refine subset_antisymm (Set.iUnion₂_subset fun v hv => ?_)
        (Set.subset_iUnion₂_of_subset 1 h subset_rfl)
      obtain rfl : 1 = v := by simpa using hv
      rfl
    rw [e, Function.Injective.encard_image (fun _ _ => by simp), encard_walk_to_zero j 1]
    rfl
  | j + 1, i + 1 => by
    have h : (hasse ℕ).Adj (i + 1) i := by simp
    have h' : (hasse ℕ).Adj (i + 1) (i + 2) := by simp
    have e : {w : (hasse ℕ).Walk (i + 1) 0 | w.length = j + 1} =
        Walk.cons h '' {w : (hasse ℕ).Walk i 0 | w.length = j} ∪
          Walk.cons h' '' {w : (hasse ℕ).Walk (i + 2) 0 | w.length = j} := by
      rw [Walk.setOfPred_length_eq_add_one]
      refine subset_antisymm (Set.iUnion₂_subset fun v hv => ?_)
        (Set.union_subset (Set.subset_iUnion₂_of_subset i h subset_rfl)
          (Set.subset_iUnion₂_of_subset (i + 2) h' subset_rfl))
      obtain rfl | rfl : i + 2 = v ∨ v = i := by simpa using hv
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    rw [e, Set.encard_union_eq, Function.Injective.encard_image (fun _ _ => by simp),
      Function.Injective.encard_image (fun _ _ => by simp), encard_walk_to_zero j i,
      encard_walk_to_zero j (i + 2)]
    · norm_cast
    · rw [Set.disjoint_left]
      rintro _ ⟨w, -, rfl⟩ ⟨w', -, h⟩
      simp at h

/-- The number that the proofs define by a recursion is the number of the walks of length `j` on
the half-line from its end to the vertex `i`, for all `i` and `j`. -/
theorem encard_walk_hasse_nat (j i : ℕ) :
    {w : (hasse ℕ).Walk 0 i | w.length = j}.encard = Subfactor.stemWalk j i := by
  rw [← encard_walk_to_zero, ← Walk.reverse_injective.encard_image]
  congr 1
  ext w
  exact ⟨fun ⟨v, hv, h⟩ => h ▸ (v.length_reverse.trans hv),
    fun h => ⟨w.reverse, w.length_reverse.trans h, w.reverse_reverse⟩⟩

end Published2.Links.Graph
