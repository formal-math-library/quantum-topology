import Canon.Lemmas.GroupTheory.SurfaceDegree
import Canon.Lemmas.Manifold3.CyclicSurgery.CappedWords
import Canon.Published2.SurfaceGroup.Handles

/-!
# Products of the commutators of handles

The proofs on the degree of a map of surfaces number the two generators of the `i`-th handle of a
surface by the pairs `(i, 0)` and `(i, 1)`.  In the official word of a list of handles they are
numbered by the two copies of `i` in a disjoint union.

## Main results

* `Published2.Links.SurfaceHandles.freeGroupCongr_handleWord`: after this change of the numbering
  the words are the same.
-/

namespace Published2.Links.SurfaceHandles

/-- **Handles.**  With the generators numbered by pairs, the official product of the commutators of
a list of handles is that of the proofs. -/
theorem freeGroupCongr_handleWord {g : ℕ} (l : List (Fin g)) :
    FreeGroup.freeGroupCongr (Manifold3.CyclicSurgery.handlePair g) (SurfaceGroup.handleWord l) =
      SurfaceDegree.handles l := by
  rw [SurfaceGroup.handleWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [Manifold3.CyclicSurgery.handlePair, commutatorElement_def]

end Published2.Links.SurfaceHandles
