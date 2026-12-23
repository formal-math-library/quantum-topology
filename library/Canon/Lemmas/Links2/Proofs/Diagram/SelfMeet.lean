import Canon.Diagram.StateGraph
import Canon.Lemmas.Diagram.CrossingDependency

/-!
# Crossings that meet one circle of a state

At a state of a link diagram a crossing meets one circle or two. The proofs say the first through
`Diagram.PD.IsSelfMeet`; officially such a crossing is a loop of the state graph
`Diagram.PD.stateGraph`.

## Main results

* `Published2.Links.SelfMeet.isSelfMeet_iff`: the two descriptions agree for all diagrams, states
  and crossings.
-/

namespace Published2.Links.SelfMeet

/-- For every diagram, every state and every crossing, the crossing meets one circle of the state in
the sense of the proofs exactly when it is a loop of the official state graph. -/
theorem isSelfMeet_iff (D : Diagram.PD) (s : D.State) (c : D.Crossing) :
    D.IsSelfMeet s c ↔ ∃ C, (D.stateGraph s).IsLoopAt c C := by
  refine ⟨fun h => ⟨_, Sym2.eq_iff.2 (Or.inl ⟨rfl, h⟩)⟩, fun ⟨C, h⟩ => ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨h₀, h₂⟩ | ⟨h₂, h₀⟩ <;> exact h₀.symm.trans h₂

end Published2.Links.SelfMeet
