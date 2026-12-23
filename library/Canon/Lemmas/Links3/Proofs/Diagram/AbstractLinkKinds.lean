import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.Links3.Proofs.Diagram.AbstractDiagrams
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Published3.Diagram.AbstractLinkKinds

/-!
# Knot diagrams, planar and positive diagrams among the codes of virtual links

A code of a virtual link diagram is an abstract link diagram with standard numbers of the ends at
the crossings.  It has one component, is planar, or is positive exactly when the abstract link
diagram is so in the official sense.

## Main results

* `Published3.Links.AbstractDiagram.isKnotDiagram_ofCode_iff`: knot diagrams.
* `Published3.Links.AbstractDiagram.isPlanar_ofCode_iff`: planar diagrams.
* `Published3.Links.AbstractDiagram.isPositive_ofOrientedCode_iff`: positive diagrams.
-/

namespace Published3.Links.AbstractDiagram

/-- **Knot diagrams agree.**  A code has one component exactly when its abstract link diagram is
a single closed curve in the official sense. -/
theorem isKnotDiagram_ofCode_iff (D : Canon.UnorientedDiagram) :
    (ofCode D).IsKnotDiagram ↔ D.IsKnotDiagram := by
  have hopp : D.opposite.Injective := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (add_right_cancel h2)
  let s := Canon.generatedSetoid D.edge D.opposite
  have hD : D.numComponents = Nat.card (Quotient s) + D.numFreeCircles :=
    congrArg (· + _) (Canon.numClassesUnder_eq_card_quotient D.edge.injective hopp)
  have hs : (∀ x y : Fin D.numCrossings × ZMod 4, Relation.EqvGen
      (fun x y => y = (ofCode D).edge x ∨ y = (x.1, x.2 + 2)) x y) ↔ ∀ x y, s x y :=
    have h : (fun x y : Fin D.numCrossings × ZMod 4 => y = (ofCode D).edge x ∨
        y = (x.1, x.2 + 2)) = fun x y => D.edge x = y ∨ D.opposite x = y :=
      funext₂ fun x y => propext (or_congr eq_comm eq_comm)
    forall₂_congr fun x y => iff_of_eq (congrFun₂ (congrArg Relation.EqvGen h) x y)
  rw [Canon.UnorientedDiagram.IsKnotDiagram, hD]
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · have : IsEmpty (Fin D.numCrossings × Fin 4) := by rw [h0]; infer_instance
    rw [Nat.card_of_isEmpty, zero_add]
    exact ⟨fun h => h.elim And.right fun h => absurd h0 h.1, fun h => Or.inl ⟨h0, h⟩⟩
  · have hne : Nonempty (Quotient s) := ⟨Quotient.mk s (⟨0, h0⟩, 0)⟩
    have hpos : 0 < Nat.card (Quotient s) := Nat.card_pos
    have h1 : Nat.card (Quotient s) = 1 ↔ ∀ x y, s x y := by
      rw [Nat.card_eq_one_iff_unique, and_iff_left hne]
      exact ⟨fun h x y => Quotient.exact (h.elim _ _),
        fun h => ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (h x y)⟩⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨-, hl, h⟩)
      · exact absurd h h0.ne'
      · rw [h1.2 (hs.1 h)]
        exact congrArg (1 + ·) hl
    · exact fun h => Or.inr ⟨h0.ne', by change D.numFreeCircles = 0; omega,
        hs.2 (h1.1 (by omega))⟩

/-- **Planar diagrams agree.**  A code is planar exactly when its abstract link diagram is so in the
official sense. -/
theorem isPlanar_ofCode_iff (D : Canon.UnorientedDiagram) :
    (ofCode D).IsPlanar ↔ D.IsPlanar :=
  D.isPlanar_iff_isPlanarPairing.symm

/-- **Positive diagrams agree.**  All crossings of an oriented code have the sign `1` exactly when
its abstract link diagram is positive in the official sense. -/
theorem isPositive_ofOrientedCode_iff (D : Canon.LinkDiagram) :
    (ofOrientedCode D).IsPositive ↔ D.IsPositiveDiagram := by
  have key : ∀ p : Bool, (∀ i : Fin 4, decide (i = 1 ∨ i = 3) = true →
      (![false, p, true, !p] : Fin 4 → Bool) i = true →
        (![false, p, true, !p] : Fin 4 → Bool) (i + 1) = true) ↔ p = true := by decide
  exact forall_congr' fun c => key (D.isPositive c)

end Published3.Links.AbstractDiagram
