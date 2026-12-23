import Canon.GaussDiagram.Based
import Canon.GaussDiagram.KnotRealizable
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Virtual.CrossingExamples

/-!
# Two crossed arrows

The based Gauss diagram of two arrows that cross each other, the Gauss diagram on the circle from
which it is cut, and two facts on Gauss diagrams on the circle: a diagram without arrows comes
from the round circle, and two crossed arrows of opposite signs are removed by a second
Reidemeister move of Gauss diagrams.
-/

namespace BasedGaussDiagram

/-- Two arrows of signs `s` and `t` that cross each other: from the base point one meets the two
tails and then the two heads, in the same order. -/
def crossedPair (s t : ℤˣ) : BasedGaussDiagram where
  arrows := 2
  partner := fun i => i + 2
  isHead := fun i => decide (2 ≤ i.val)
  sign := ![s, t, s, t]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner i := by fin_cases i <;> rfl

end BasedGaussDiagram

namespace GaussDiagramB

/-- Two arrows of signs `s` and `t` that cross each other on one circle: the two tails are
followed by the two heads, in the same order. -/
abbrev crossedCircle (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), tail 1, head 0, head 1]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- One circle without arrows. -/
abbrev emptyCircle : GaussDiagramB 1 where
  arrows := 0
  circle := fun _ => Cycle.nil
  sign := fun _ => 1
  nodup := by decide
  mem_iff := by decide

/-- A Gauss diagram without arrows on one circle is the Gauss diagram of the round circle. -/
theorem isKnotRealizable_of_arrows_eq_zero (G : GaussDiagramB 1) (h : G.arrows = 0) :
    G.IsKnotRealizable := by
  let D := Diagram.Example.roundPlane
  exact ⟨D, (Virtual.Witnesses.no_crossings_iff
    (fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (fun i s _ _ => D.localWrithe (D i s) = 1) (fun _ _ _ _ _ _ _ _ hc => hc.2.1) G).2 h⟩

/-- Two crossed arrows of opposite signs give the same virtual knot as the circle without
arrows: a second Reidemeister move of Gauss diagrams removes them. -/
theorem virtualEquiv_crossedCircle (s : ℤˣ) : (crossedCircle s (-s)).VirtualEquiv emptyCircle := by
  have h : ∀ s : ℤˣ, VirtualEquiv.Step emptyCircle (crossedCircle s (-s)) := by decide
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (h s))

end GaussDiagramB
