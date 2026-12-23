/-
Crossing sets in the proof of the torus theorem.
-/
import Canon.Lemmas.TorusTheorem.Plane
import Canon.Published3.GroupTheory.Wall

/-!
# Crossing sets in the proof of the torus theorem

The proof of the torus theorem says that two sets cross when each side of one meets each side of
the other.  Officially the walls with these sets as half-spaces cross.

## Main results

* `Published2.Links.TorusTheorem.crosses_iff`: the two notions agree.
-/

namespace Published2.Links.TorusTheorem

/-- **Crossing sets.**  Two sets cross in the sense of the proofs if and only if the walls with these
half-spaces do officially. -/
theorem crosses_iff {W : Type*} {Z D : Set W} :
    TorusTheorem.Crosses Z D ↔ Published3.WallsCross Z D := by
  rw [TorusTheorem.Crosses, Published3.WallsCross, ← Set.nonempty_compl, Set.compl_union,
    Set.sdiff_eq, Set.sdiff_eq, Set.inter_comm D]

end Published2.Links.TorusTheorem
