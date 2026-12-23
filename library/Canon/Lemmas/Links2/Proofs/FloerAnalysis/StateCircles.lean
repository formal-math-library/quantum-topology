import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Axioms

/-!
# The number of circles of a state

The proofs on the homology of branched double covers count the elements of the type of circles of
a state, `FloerAnalysis.Rigidity.circles`.  The official number of circles,
`Diagram.PD.numCircles`, is read off from the cycles of a permutation of the ends of the edges.

## Main result

* `Published2.Links.FloerAnalysis.circles_eq_numCircles`: the two numbers are equal for every
  diagram and every state.
-/

namespace Published2.Links.FloerAnalysis

/-- The number of elements of the type of circles of a state of a diagram is the official number
of circles of that state. -/
theorem circles_eq_numCircles {D : Diagram.PD} (s : D.State) :
    FloerAnalysis.Rigidity.circles s = D.numCircles s :=
  D.card_circle s

end Published2.Links.FloerAnalysis
