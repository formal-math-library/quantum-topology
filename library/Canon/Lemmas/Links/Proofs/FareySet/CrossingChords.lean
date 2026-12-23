import Canon.Lemmas.Combinatorics.NoncrossingTrees
import Canon.Lemmas.FareySet.Circular
import Mathlib.Order.Circular.ZMod

/-!
# Crossing chords of a polygon

`NoncrossingPartition.Crosses` is a relation between ordered pairs of vertices of a polygon, the
elements of `Fin n`. `FareySet.Crosses` is a relation between unordered pairs of points of any
cyclically ordered set. For the vertices of a polygon, in their cyclic order, the two relations are
the same.

## Main result

* `Published.Links.CrossingChords.crosses_iff`: the two relations agree.
-/

namespace Published.Links.CrossingChords

variable {n : ℕ}

/-- Four vertices of a polygon are in cyclic order exactly when the second is strictly between the
first and the third and the fourth strictly between the third and the first. -/
theorem cyclic_iff {a b c d : Fin n} :
    NoncrossingPartition.Cyclic a b c d ↔ sbtw a b c ∧ sbtw c d a := by
  change _ ↔ (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) ∧
    (c < d ∧ d < a ∨ d < a ∧ a < c ∨ a < c ∧ c < d)
  simp only [NoncrossingPartition.Cyclic, Fin.lt_def]
  omega

/-- **The two notions of crossing chords agree**: `NoncrossingPartition.Crosses`, for two ordered
pairs of vertices of a polygon, holds exactly when `FareySet.Crosses` does, for the two unordered
pairs in the cyclic order of the vertices. -/
theorem crosses_iff (e f : Fin n × Fin n) :
    NoncrossingPartition.Crosses e f ↔ FareySet.Crosses s(e.1, e.2) s(f.1, f.2) := by
  rw [FareySet.crosses_iff, ← cyclic_iff, ← cyclic_iff, NoncrossingPartition.Crosses]

end Published.Links.CrossingChords
