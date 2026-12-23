import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Canon.Published2.RibbonSlices.Slice

/-!
# Events of ribbon graphs and elementary ribbon graphs

The proofs read a polygonal ribbon graph from below to above as a sequence of events,
`Canon.Skein.RibbonLevel.Event`: a strand passes a vertex, a minimum, a maximum or a coupon.  When
the strands are coloured by the objects and the coupons by the morphisms of a category, an event at
which no strand just passes is an official elementary ribbon graph that is not a crossing, and there
are no others.

## Main results

* `Published2.Links.RibbonEvent.eventEquiv`: events and elementary ribbon graphs.
* `src_eventEquiv`, `tgt_eventEquiv`: they have the same rows below and above.
-/

open CategoryTheory RibbonGraphB Canon.Skein.RibbonLevel Published2.RibbonSlices

universe v u

namespace Published2.Links.RibbonEvent

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The events of ribbon graphs coloured by the category `C`. -/
abbrev ColouredEvent := Event C fun l m : List (C × Bool) =>
  tensorList (l.map RibbonDiagramB.signedObj) ⟶ tensorList (m.map RibbonDiagramB.signedObj)

/-- The elementary ribbon graphs that are not crossings, with their rows. -/
abbrev PlanarPiece :=
  {p : Σ l m, Piece C l m // ∀ x y front, p ≠ ⟨_, _, .crossing x y front⟩}

/-- The events are the elementary ribbon graphs that are not crossings, and for every colour and
direction a strand that just passes. -/
def eventEquiv : (C × Bool) ⊕ PlanarPiece C ≃ ColouredEvent C where
  toFun
    | .inl a => .pass a
    | .inr ⟨⟨_, _, .cup X ε⟩, _⟩ => .minimum (X, ε)
    | .inr ⟨⟨_, _, .cap X ε⟩, _⟩ => .maximum (X, ε)
    | .inr ⟨⟨l, m, .coupon f⟩, _⟩ => .coupon ⟨l, m, f⟩
    | .inr ⟨⟨_, _, .crossing x y front⟩, h⟩ => absurd rfl (h x y front)
  invFun
    | .pass a => .inl a
    | .minimum a => .inr ⟨⟨_, _, .cup a.1 a.2⟩, fun _ _ _ h => by cases h⟩
    | .maximum a => .inr ⟨⟨_, _, .cap a.1 a.2⟩, fun _ _ _ h => by cases h⟩
    | .coupon ⟨l, m, f⟩ => .inr ⟨⟨l, m, .coupon f⟩, fun _ _ _ h => by cases h⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨⟨_, _, .cup _ _⟩, _⟩ => rfl
    | .inr ⟨⟨_, _, .cap _ _⟩, _⟩ => rfl
    | .inr ⟨⟨_, _, .coupon _⟩, _⟩ => rfl
    | .inr ⟨⟨_, _, .crossing x y front⟩, h⟩ => absurd rfl (h x y front)
  right_inv g := by cases g <;> rfl

variable {C}

/-- The row below an event is the official one; a passing strand has itself below. -/
theorem src_eventEquiv (a : (C × Bool) ⊕ PlanarPiece C) :
    (eventEquiv C a).src = a.elim (fun x => [x]) fun p => p.1.1 := by
  obtain a | ⟨⟨_, _, p⟩, h⟩ := a
  · rfl
  · cases p with
    | crossing x y front => exact absurd rfl (h x y front)
    | _ => rfl

/-- The row above an event is the official one; a passing strand has itself above. -/
theorem tgt_eventEquiv (a : (C × Bool) ⊕ PlanarPiece C) :
    (eventEquiv C a).tgt = a.elim (fun x => [x]) fun p => p.1.2.1 := by
  obtain a | ⟨⟨_, _, p⟩, h⟩ := a
  · rfl
  · cases p with
    | crossing x y front => exact absurd rfl (h x y front)
    | _ => rfl

end Published2.Links.RibbonEvent
