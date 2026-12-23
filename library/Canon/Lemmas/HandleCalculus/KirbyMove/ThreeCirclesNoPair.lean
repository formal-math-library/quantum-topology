/-
Two circles through one disc are no cancelling pair.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyMove.ThreeCircles

/-!
# Two circles through one disc are no cancelling pair

* `HandleCalculus.ThreeCircles.not_isCancellingPair`: when two framed circles link the dotted
  circle, neither forms a cancelling pair with it added to the other.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace HandleCalculus.ThreeCircles

/-- The three circles are not the last one with a cancelling pair: the remaining circle would
pass through every disc of the dotted one. -/
theorem not_isCancellingPair : ¬ small.IsCancellingPair large := by
  rintro ⟨a, b, ι, -, ha, -, hι, -, -, -, Δ, ⟨hsm, -, -, hbd⟩, hmiss, -⟩
  change Fin 3 at a b
  change Fin 1 ↪ Fin 3 at ι
  obtain rfl : a = 0 := ha
  let o : Fin 1 := 0
  have hr : ι o ∈ ({(0 : Fin 3), b} : Set (Fin 3))ᶜ := hι ▸ ⟨o, rfl⟩
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 fun h : ι o = 0 => hr (Or.inl h)
  refine linking_ne_zero k ?_
  rw [hk]
  exact circles.sphereLinkingNumber_eq_zero_of_disc (ι o) 0 hsm hbd fun w hw ⟨t, ht⟩ =>
    hmiss (ι o) (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h)) t ⟨w, hw, ht.symm⟩

end HandleCalculus.ThreeCircles
