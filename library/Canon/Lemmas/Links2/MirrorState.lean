/-
Enhanced states of crossingless diagrams, and the relabelling of the marked circle.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.LinkPoly.KauffmanWitness

/-!
# Enhanced states for the tests of the mirror image

## Main definitions

* `Published2.MirrorState.round b`: the round circle with the label `b`.
* `Published2.MirrorState.relabel S`: a reduced enhanced state with its marked circle relabelled
  `x`.
* `Published2.MirrorState.twoRound`: two disjoint circles, both labelled `1`, the first one marked.
-/

namespace Published2.MirrorState

open Diagram KhovanovB LinkPoly.KauffmanWitness

/-- The enhanced state of the round circle with the given label. -/
def round (b : Bool) : EnhancedState unknot := ⟨fun c => c.elim0, fun _ => b⟩

/-- The state with the marked circle relabelled `x`. -/
def relabel {D : PD} {p : D.Edge} (S : ReducedState D p) : EnhancedState D :=
  ⟨S.1.state, Function.update S.1.label (D.circleOf S.1.state p) true⟩

/-- Relabelling keeps different reduced states different. -/
theorem relabel_injective {D : PD} {p : D.Edge} :
    Function.Injective (relabel (D := D) (p := p)) := by
  rintro ⟨⟨s, f⟩, hf⟩ ⟨⟨t, g⟩, hg⟩ h
  obtain rfl : s = t := congrArg EnhancedState.state h
  have h' : Function.update f (D.circleOf s p) true = Function.update g (D.circleOf s p) true :=
    eq_of_heq (EnhancedState.mk.inj h).2
  refine Subtype.ext (congrArg (EnhancedState.mk s) (funext fun C => ?_))
  by_cases hC : C = D.circleOf s p
  · rw [hC]
    exact Eq.trans hf (Eq.symm hg)
  · have := congrFun h' C
    rwa [Function.update_of_ne hC, Function.update_of_ne hC] at this

/-- Two disjoint circles, both labelled `1`, the first one marked. -/
def twoRound : ReducedState (unlink 2) (Sum.inr (0 : Fin 2)) :=
  ⟨⟨fun c => c.elim0, fun _ => false⟩, rfl⟩

end Published2.MirrorState
