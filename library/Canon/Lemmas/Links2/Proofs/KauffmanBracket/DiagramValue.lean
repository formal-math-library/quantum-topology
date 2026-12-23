import Canon.Bridge.Proofs.Diagram.SlotMatch
import Canon.Lemmas.Links2.Proofs.Diagram.UnorientedCode
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Published2.KauffmanBracket.Diagram

/-!
# The Kauffman bracket of a diagram at a unit

`Canon.Skein.SpaceBracket.diagramValue` is the value at a unit of the Kauffman bracket of a code of
a link diagram, if the code is planar, and `0` otherwise. The official diagrams are planar by
definition, and `Published2.KauffmanBracket.diagramValue` is the value of their bracket.

## Main results

* `Published2.Links.KauffmanBracket.diagramValue_toUnoriented`: the values of an official diagram
  and of its code agree.
* `Published2.Links.KauffmanBracket.diagramValue_ofUnoriented`: the same for a planar code and the
  official diagram read from it.
* `Published2.Links.KauffmanBracket.curlFactor_eq`: the factors of a positive curl agree.
-/

open Diagram PD

namespace Published2.Links.KauffmanBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- An official diagram and its code with the over strands on fixed slots draw one picture. -/
def slotMatch (P : PD) : SlotMatch P.toUnoriented P where
  dart := P.slotMap
  dart_edge := P.slotMap_edge_toUnoriented
  dart_turn _ := Prod.ext rfl (add_right_comm _ _ _)
  isOver_one c := P.isOver_slotMap (c, 1)
  loops_eq := rfl

/-- **The Kauffman brackets at a unit agree**: the value of the code of an official diagram is the
official value of the diagram. -/
theorem diagramValue_toUnoriented (P : PD) :
    Canon.Skein.SpaceBracket.diagramValue A P.toUnoriented =
      Published2.KauffmanBracket.diagramValue A P :=
  (Canon.Skein.SpaceBracket.diagramValue_eq A P.isPlanar_toUnoriented).trans
    (((slotMatch P).bracketAt_eq A).symm.trans (LinkPoly.eval₂_kauffmanBracket A P).symm)

/-- The value of a planar code is the official value of the diagram read from it. -/
theorem diagramValue_ofUnoriented {D : Canon.UnorientedDiagram} (h : D.IsPlanar) :
    Canon.Skein.SpaceBracket.diagramValue A D =
      Published2.KauffmanBracket.diagramValue A (ofUnoriented D h) := by
  rw [← diagramValue_toUnoriented, Diagram.toUnoriented_ofUnoriented]

/-- The factors of a positive curl agree. -/
theorem curlFactor_eq :
    Canon.Skein.SpaceBracket.curlFactor A = Published2.KauffmanBracket.curlFactor A :=
  rfl

end Published2.Links.KauffmanBracket
