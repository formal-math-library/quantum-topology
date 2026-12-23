import Canon.Lemmas.Diagram.CheckerState
import Canon.Published.LinkDiagram.DualState

/-!
# The dual of a Kauffman state

The library has two names for the state that smooths every crossing of a link diagram in the way
that a given state does not use: `Published.LinkDiagram.dualState` and `Diagram.PD.compState`. They
are equal for every state of every diagram.

## Main results

* `Published.Links.DualState.compState_eq`: the two states are equal.
-/

namespace Published.Links.DualState

/-- The complementary state `Diagram.PD.compState` is the dual state
`Published.LinkDiagram.dualState`, for every state of every link diagram. -/
theorem compState_eq (D : Diagram.PD) (s : D.State) :
    D.compState s = LinkDiagram.dualState s :=
  rfl

end Published.Links.DualState
