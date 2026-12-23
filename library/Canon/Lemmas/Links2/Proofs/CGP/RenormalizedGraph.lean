import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Published2.LongHopfLink

/-!
# Diagrams of the renormalised invariant

The proofs about the renormalised invariant of ribbon graphs coloured by weight modules have an open
Hopf link and closed ribbon diagrams of their own. Both are official notions written out.
-/

open CategoryTheory

namespace Published2.Links.CGP

/-- **The open Hopf link.** For all objects `V` and `W` of a monoidal category with duals the open
Hopf link of the proofs, with the strand coloured `V` and the circle coloured `W`, is the official
long Hopf link. -/
theorem openHopf_eq {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] (V W : C) :
    RibbonDiagramB.openHopf V W = LongHopfLink.diagram V W :=
  rfl

/-- **Closed diagrams.** For every `r` the closed diagrams of the proofs are the official ribbon
diagrams in the cube, coloured by weight modules, with no end on the bottom and the top face. -/
theorem closedDiagram_eq (r : ℕ) [NeZero r] :
    _root_.CGP.ClosedDiagram r =
      RibbonGraphB.Diagram (C := QuantumGroup.UnrolledSl2.WeightModuleB r) .empty .empty :=
  rfl

end Published2.Links.CGP
