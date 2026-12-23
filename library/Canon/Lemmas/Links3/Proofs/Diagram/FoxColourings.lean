import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Other.Proofs.Knot.Diagram.Colouring

/-!
# Fox colourings of the two codes of link diagrams

The codes `Canon.UnorientedDiagram` colour the slots of their crossings, the official codes
`Diagram.PD` colour their darts.  A planar code has as many Fox colourings as the official code
read from it, and an official code as many as the code in which the over strands lie on the odd
slots.

## Main results

* `Published3.Links.UnorientedDiagram.numFoxColourings_ofUnoriented`,
  `numFoxColourings_toUnoriented`: the numbers of Fox colourings agree.
-/

namespace Published3.Links.UnorientedDiagram

open Diagram.PD

/-- **The numbers of Fox colourings agree**: a planar code has as many as the official code read
from it, for every modulus. -/
theorem numFoxColourings_ofUnoriented {D : Canon.UnorientedDiagram} (h : D.IsPlanar) (p : ℕ) :
    (ofUnoriented D h).numFoxColourings p = D.numFoxColourings p := by
  have hs : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  refine Nat.card_congr
    { toFun := fun C => ⟨Sum.elim C.dart C.loop, C.dart_edge,
        fun c => (C.dart_opp (c, 1) rfl).symm, fun c => (C.dart_add (c, 0) rfl).symm⟩
      invFun := fun f => ⟨f.1 ∘ Sum.inl, f.1 ∘ Sum.inr, f.2.1, ?_, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun f => Subtype.ext (Sum.elim_comp_inl_inr f.1) }
  · rintro ⟨c, s⟩ hd
    rcases hs s with rfl | rfl | rfl | rfl
    exacts [absurd hd Bool.false_ne_true, (f.2.2.1 c).symm, absurd hd Bool.false_ne_true, f.2.2.1 c]
  · rintro ⟨c, s⟩ hd
    rcases hs s with rfl | rfl | rfl | rfl
    · exact (f.2.2.2 c).symm
    · exact absurd hd.symm Bool.false_ne_true
    · exact (add_comm _ _).trans ((f.2.2.2 c).symm.trans (congrArg (2 * ·) (f.2.2.1 c)))
    · exact absurd hd.symm Bool.false_ne_true

/-- **The numbers of Fox colourings agree**: an official code has as many as the code read from it
with the over strands on the odd slots, for every modulus. -/
theorem numFoxColourings_toUnoriented (P : Diagram.PD) (p : ℕ) :
    P.toUnoriented.numFoxColourings p = P.numFoxColourings p :=
  (numFoxColourings_ofUnoriented P.isPlanar_toUnoriented p).symm.trans
    ((iso_ofUnoriented_toUnoriented P).numFoxColourings_eq p)

end Published3.Links.UnorientedDiagram
