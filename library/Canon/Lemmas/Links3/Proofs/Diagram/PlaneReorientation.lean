import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic

/-!
# Reversed components of the two kinds of plane diagrams

A plane diagram of the official kind has curves of period `2π`, one of the other kind has curves of
period one.  Running some of the components backwards is the same operation on both.

## Main results

* `Published3.Links.PlaneDiagram.toPeriodOne_reorient`, `ofPeriodOne_reverseComponents`: the two
  translations, which are inverse to each other, keep the reversal of components.
-/

namespace Published3.Links.PlaneDiagram

open SharedLemmasB.PlaneDiagram

/-- **The reversals of components agree**: reading an official diagram with period one carries the
diagram with some components reversed to the diagram with the same components reversed. -/
theorem toPeriodOne_reorient {n : ℕ} (D : Diagram.PlaneDiagram n) (ε : Fin n → Bool) :
    toPeriodOne (D.reorient ε) = (toPeriodOne D).reverseComponents ε := by
  have h : ∀ i t, Diagram.PlaneDiagram.flipParam (ε i) (2 * Real.pi * t) =
      2 * Real.pi * Canon.PlaneDiagram.flipParam (ε i) t := fun i t => by
    cases ε i <;> simp [Canon.PlaneDiagram.flipParam, Diagram.PlaneDiagram.flipParam]
  unfold toPeriodOne Canon.PlaneDiagram.reverseComponents
  congr 1 <;> funext i t
  · exact congrArg (fun u => coordPair (D i u)) (h i t)
  · exact congrArg (D.IsOver i) (h i t)

/-- **The reversals of components agree**: reading a diagram of period one as an official diagram
carries the diagram with some components reversed to the diagram with the same components
reversed. -/
theorem ofPeriodOne_reverseComponents (D : Canon.PlaneDiagram) (r : Fin D.numComponents → Bool) :
    ofPeriodOne (D.reverseComponents r) = (ofPeriodOne D).reorient r := by
  have h : ∀ i t, Canon.PlaneDiagram.flipParam (r i) (t / (2 * Real.pi)) =
      Diagram.PlaneDiagram.flipParam (r i) t / (2 * Real.pi) := fun i t => by
    cases r i <;> simp [Canon.PlaneDiagram.flipParam, Diagram.PlaneDiagram.flipParam, neg_div]
  refine Diagram.PlaneDiagram.ext (fun i t => ?_) fun i t => ?_
  · exact congrArg (fun u => coordPair.symm (D.curve i u)) (h i t)
  · exact iff_of_eq (congrArg (D.IsOver i) (h i t))

end Published3.Links.PlaneDiagram
