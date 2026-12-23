/-
The order of the selected triangles of a winding frame.
-/
import Mathlib.Logic.Function.Defs

/-!
# The order of the generators over the knot's diagram

The generator of the class of `t` over a generator `p` of the knot's diagram has
`a + t - A p` full turns.  A non-negative triangle from it to `q` that avoids `w` has no missed
turns, so `A p ≤ t`, and one that avoids `z` has none in excess, so `t ≤ A p`.  Counting the
first for `A q ≤ t` and the second for `t < A q`, a cycle of different generators uses one kind
only, and there is none.  So the selected maps are triangular on the class.
-/

open Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- A cycle of steps of two kinds of which the first end in `P` and start in it or on its edge and
the second end outside uses one kind only, when no step of the first kind starts outside `P`. -/
theorem transGen_self_cases {G : Type*} {r s : G → G → Prop} {P : G → Prop}
    (hr : ∀ x y, r x y → P x ∧ P y) (hs : ∀ x y, s x y → ¬ P y) {x : G}
    (h : Relation.TransGen (fun x y => r x y ∨ s x y) x x) :
    Relation.TransGen r x x ∨ Relation.TransGen s x x := by
  have key : ∀ {y}, Relation.TransGen (fun x y => r x y ∨ s x y) x y →
      (P y → Relation.TransGen r x y) ∧ (¬ P x → ¬ P y ∧ Relation.TransGen s x y) := by
    intro y hy
    induction hy with
    | single h =>
      rcases h with h | h
      · exact ⟨fun _ => .single h, fun hx => absurd (hr _ _ h).1 hx⟩
      · exact ⟨fun hP => absurd hP (hs _ _ h), fun _ => ⟨hs _ _ h, .single h⟩⟩
    | tail _ h ih =>
      rcases h with h | h
      · exact ⟨fun _ => (ih.1 (hr _ _ h).1).tail h, fun hx => absurd (hr _ _ h).1 (ih.2 hx).1⟩
      · exact ⟨fun hP => absurd hP (hs _ _ h), fun hx => ⟨hs _ _ h, (ih.2 hx).2.tail h⟩⟩
  by_cases hx : P x
  · exact Or.inl ((key h).1 hx)
  · exact Or.inr ((key h).2 hx).2

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
