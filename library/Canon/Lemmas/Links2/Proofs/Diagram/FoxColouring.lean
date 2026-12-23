import Canon.Bridge.Proofs.Diagram.Code
import Canon.Diagram.FoxColouring
import Canon.Other.Proofs.Knot.Diagram.Colouring

/-!
# Fox colourings

The proofs colour the edge-ends and the free circles of a code by one function,
`Canon.UnorientedDiagram.IsFoxColouring`; the official colourings `Diagram.PD.FoxColouring` are
pairs of a colouring of the darts and one of the components without crossings. The two notions
agree for every planar code and every modulus.

## Main results

* `Published2.Links.Diagram.isFoxColouring_iff`: a function is a colouring in the sense of the
  proofs exactly when its two parts form an official colouring.
* `Published2.Links.Diagram.foxColouringEquiv`: the bijection between the colourings.
* `Published2.Links.Diagram.numFoxColourings_ofUnoriented`: the numbers of colourings agree.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

variable {D : Canon.UnorientedDiagram} (h : D.IsPlanar) (p : ℕ)

/-- The colourings of a planar code in the sense of the proofs correspond to the official ones, the
colours at the edge-ends and of the free circles being kept. -/
def foxColouringEquiv : {f // D.IsFoxColouring p f} ≃ (ofUnoriented D h).FoxColouring p where
  toFun f :=
    { dart := fun x => f.1 (.inl x)
      loop := fun i => f.1 (.inr i)
      dart_edge := f.2.1
      dart_opp := by
        rintro ⟨c, i⟩ hi
        have key : ∀ i : ZMod 4, (decide (i = 1 ∨ i = 3) == true) = true → i = 1 ∨ i = 3 := by
          decide
        rcases key i hi with rfl | rfl
        · exact (f.2.2.1 c).symm
        · exact f.2.2.1 c
      dart_add := by
        rintro ⟨c, i⟩ hi
        have key : ∀ i : ZMod 4, (decide (i = 1 ∨ i = 3) == true) = false → i = 0 ∨ i = 2 := by
          decide
        rcases key i hi with rfl | rfl
        · exact (f.2.2.2 c).symm
        · exact (add_comm _ _).trans ((f.2.2.2 c).symm.trans (congrArg (2 * ·) (f.2.2.1 c))) }
  invFun F := ⟨Sum.elim F.dart F.loop, F.dart_edge, fun c => (F.dart_opp (c, 1) rfl).symm,
    fun c => (F.dart_add (c, 0) rfl).symm⟩
  left_inv f := Subtype.ext (Sum.elim_comp_inl_inr f.1)
  right_inv _ := rfl

/-- A function on the edge-ends and free circles of a planar code is a Fox colouring in the sense of
the proofs exactly when its two parts are the colours of an official Fox colouring. -/
theorem isFoxColouring_iff (f : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → ZMod p) :
    D.IsFoxColouring p f ↔ ∃ F : (ofUnoriented D h).FoxColouring p,
      (∀ x, F.dart x = f (.inl x)) ∧ ∀ i, F.loop i = f (.inr i) := by
  refine ⟨fun hf => ⟨foxColouringEquiv h p ⟨f, hf⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨F, hd, hl⟩
  obtain rfl : f = Sum.elim F.dart F.loop := funext (Sum.rec (fun x => (hd x).symm)
    fun i => (hl i).symm)
  exact ((foxColouringEquiv h p).symm F).2

/-- The proofs and the official definition count the same number of Fox colourings. -/
theorem numFoxColourings_ofUnoriented :
    (ofUnoriented D h).numFoxColourings p = D.numFoxColourings p :=
  Nat.card_congr (foxColouringEquiv h p).symm

end Published2.Links.Diagram
