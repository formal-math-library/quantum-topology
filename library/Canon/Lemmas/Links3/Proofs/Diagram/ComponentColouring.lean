/-
Colourings of the edges of a code and colourings of its components.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing

/-!
# Colourings of link diagrams

A colouring `Canon.LinkDiagram.Colouring` gives a colour to every slot of a code, the same one at
the two ends of an edge and at opposite slots of a crossing, and a colour to every free circle.
This is the same as a function on the components `Diagram.PD.Component` of the official diagram.

## Main definitions

* `Published3.Links.ComponentColouring.colouringEquiv`: colourings of a code as functions on the
  components.

## Main results

* `Published3.Links.ComponentColouring.existsUnique_colouring_equiv`: the bijection is the only one
  that respects the colours.
-/

open Diagram.PD

namespace Published3.Links.ComponentColouring

/-- The colourings of a planar code are the functions on the components of its diagram. -/
def colouringEquiv (D : Canon.LinkDiagram) (h : D.IsPlanar) (κ : Type) :
    D.Colouring κ ≃ ((ofUnoriented D.toUnorientedDiagram h).Component → κ) where
  toFun C := Sum.elim
    (Quotient.lift C.colour fun a b hab =>
      (ofUnoriented D.toUnorientedDiagram h).eq_of_componentOf_eq C.colour C.colour_edge
        C.colour_opposite (congrArg Sum.inl (Quotient.sound hab)))
    C.circleColour
  invFun f :=
    { colour := fun x => f ((ofUnoriented D.toUnorientedDiagram h).componentOf x)
      colour_edge := fun x =>
        congrArg f ((ofUnoriented D.toUnorientedDiagram h).componentOf_edge x)
      colour_opposite := fun x =>
        congrArg f ((ofUnoriented D.toUnorientedDiagram h).componentOf_opp x)
      circleColour := fun k => f ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) }
  left_inv C := rfl
  right_inv f := by
    funext a
    rcases a with q | k
    · induction q using Quotient.inductionOn with | _ d => rfl
    · rfl

/-- **Colourings.** For every planar code there is exactly one bijection of its colourings with the
functions on the components of its diagram under which a slot has the colour of the component
through it, and a free circle the colour of that circle. -/
theorem existsUnique_colouring_equiv (D : Canon.LinkDiagram) (h : D.IsPlanar) (κ : Type) :
    ∃! e : D.Colouring κ ≃ ((ofUnoriented D.toUnorientedDiagram h).Component → κ),
      ∀ C : D.Colouring κ,
        (∀ x : Fin D.numCrossings × Fin 4,
          e C ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = C.colour x) ∧
        ∀ k, e C ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) = C.circleColour k := by
  refine ⟨colouringEquiv D h κ, fun C => ⟨fun x => rfl, fun k => rfl⟩, fun e he => ?_⟩
  ext C a
  rcases a with q | k
  · induction q using Quotient.inductionOn with | _ d => exact (he C).1 d
  · exact (he C).2 k

end Published3.Links.ComponentColouring
