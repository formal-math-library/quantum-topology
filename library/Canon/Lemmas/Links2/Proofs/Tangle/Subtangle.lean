import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SelectCircles
import Canon.Published2.Subtangle

/-!
# Some closed components of a tangle

The proofs about the loop expansion keep all arcs and some of the closed components of a tangle. The
result is the official subtangle for the identity on the arcs.

## Main results

* `Published2.Links.Tangle.selectCircles_eq_subtangle`: the tangle of some closed components.
-/

namespace Published2.Links.Tangle

open SkeinStructure.LoopExpansion

/-- **The tangle of all arcs and of the closed components picked out by `e`** is the official
subtangle that keeps every arc and these closed components. -/
theorem selectCircles_eq_subtangle {a c c' : ℕ} (T : TangleB a c) (e : Fin c' ↪ Fin c) :
    selectCircles T e = subtangle T (Function.Embedding.refl _) e :=
  rfl

end Published2.Links.Tangle
