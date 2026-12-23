import Canon.Lemmas.QuantumInvariant.CrossingChangeCongruence
import Canon.Topology.Knot.Braid

/-!
# The writhe of a braid word

The writhe of the closure of a braid word is defined in the library as the exponent sum of the
braid of the word (`QuantumInvariant.wordWrithe`) and as the sum of the signs of its letters
(`GeometricBraid.wordWrithe`). The two are equal.

## Main results

* `Published.Links.Braid.wordWrithe_eq`: the equality.
-/

namespace Published.Links.Braid

/-- The writhe `QuantumInvariant.wordWrithe` of a braid word, which is the exponent sum of its
braid, is its writhe `GeometricBraid.wordWrithe`, which is the sum of the signs of its letters. -/
theorem wordWrithe_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    QuantumInvariant.wordWrithe w = GeometricBraid.wordWrithe w := by
  induction w with
  | nil => exact QuantumInvariant.wordWrithe_nil
  | cons l w ih =>
    rw [QuantumInvariant.wordWrithe_cons, ih, GeometricBraid.wordWrithe, GeometricBraid.wordWrithe,
      List.map_cons, List.sum_cons]

end Published.Links.Braid
