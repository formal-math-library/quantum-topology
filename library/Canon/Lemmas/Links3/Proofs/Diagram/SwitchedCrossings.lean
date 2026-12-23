import Canon.Lemmas.Links3.Proofs.Diagram.CrossingChange
import Canon.Published3.Diagram.SwitchCrossings

/-!
# Switching several crossings of an oriented diagram, in the two codes

An official oriented code is written as a `Canon.LinkDiagram` by `Diagram.PD.toLinkDiagram`, with
the slot `0` of every crossing where the lower strand comes in.

## Main results

* `Published3.Links.SwitchedCrossings.toLinkDiagram_switchCrossings`: this carries the diagram with
  a set of crossings switched to the one with the same crossings switched.
-/

namespace Published3.Links.SwitchedCrossings

open Diagram Diagram.PD

/-- **Switching a set of crossings agrees in the two codes of oriented diagrams.** -/
theorem toLinkDiagram_switchCrossings (X : Σ D : PD, D.Orientation) (T : Finset X.1.Crossing) :
    (switchCrossings X T).1.toLinkDiagram (switchCrossings X T).2 =
      (X.1.toLinkDiagram X.2).switchSet T := by
  let f (Y : Σ D : PD, D.Orientation) : Canon.LinkDiagram := Y.1.toLinkDiagram Y.2
  change f (switchCrossings X T) = (f X).switchSet T
  induction T using Finset.induction_on with
  | empty =>
    have h : switchCrossings X ∅ = X :=
      sigma_ext rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) fun _ _ _ => rfl
    exact (congrArg f h).trans (f X).switchSet_empty.symm
  | insert c T hc ih =>
    have h (D : Canon.LinkDiagram) (hD : D = (f X).switchSet T) (c' : Fin D.numCrossings)
        (h' : c'.1 = c.1) : D.switchCrossing c' = (f X).switchSet (insert c T) := by
      subst hD
      obtain rfl : c' = c := Fin.ext h'
      exact (f X).switchSet_insert hc
    have h₂ := CrossingChange.toLinkDiagram_crossingChange (X.1.crossingChanges T)
      (X.2.crossingChanges T) c
    exact (congrArg f (X.1.crossingChanges_insert X.2 T hc)).trans (h₂.trans (h _ ih c rfl))

end Published3.Links.SwitchedCrossings
