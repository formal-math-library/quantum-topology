/-
Switching crossings keeps the shape of a move.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree

/-!
# Shapes of moves of switched diagrams

The arcs of a diagram in a disc do not see which strand is over, so a switched diagram has the same
number of arcs and crossings there.

* `KhovanovStudies.LasagnaBraid.isMoveShape_switchAt`: switching keeps the shape of a move.
-/

open GlFoam FoamCat FurtherProofs.LasagnaBraid

namespace KhovanovStudies.LasagnaBraid

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a k : ℕ}

/-- **Switching keeps the shape of a move.** -/
theorem isMoveShape_switchAt (h : IsMoveShape D U m a k) (P : Finset (Fin D.numCrossings)) :
    IsMoveShape (switchAt D P) U m a k := by
  obtain ⟨hk, hcard, hreach, hself, hthree⟩ := h
  have strands : ∀ c : Fin D.numCrossings,
      (switchAt D P).overEdge c = D.overEdge c ∧ (switchAt D P).underEdge c = D.underEdge c ∨
        (switchAt D P).overEdge c = D.underEdge c ∧ (switchAt D P).underEdge c = D.overEdge c :=
    fun c => if hc : c ∈ P then .inr (switchAt_of_mem hc) else .inl (switchAt_of_notMem hc)
  have symm : ∀ {e e' : Fin D.numEdges}, SameArc D U e e' → SameArc D U e' e := fun he => by
    induction he with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, h.2.2.symm⟩
  refine ⟨hk, hcard, hreach, fun ha (c : Fin D.numCrossings) hc hs => hself ha c hc ?_,
    fun ha (c : Fin D.numCrossings) (c' : Fin D.numCrossings) hc hc' hs =>
      hthree ha c c' hc hc' ?_⟩
  · rcases strands c with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hs
    · exact hs
    · exact symm hs
  · rcases strands c with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      rcases strands c' with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩ <;> rw [e₁, e₂, f₁, f₂] at hs <;>
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals first
      | exact .inl ⟨h₁, h₂⟩
      | exact .inl ⟨h₂, h₁⟩
      | exact .inr ⟨h₁, h₂⟩
      | exact .inr ⟨h₂, h₁⟩

end KhovanovStudies.LasagnaBraid
