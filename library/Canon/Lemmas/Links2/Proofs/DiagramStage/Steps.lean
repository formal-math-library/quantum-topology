import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.Links2.Proofs.DiagramStage.Carried
import Canon.Lemmas.Links2.Proofs.DiagramStage.CircleStep
import Canon.Lemmas.Links2.Proofs.DiagramStage.LocalStabilisation

/-!
# Moves of stages and moves of embedded diagrams

The moves of stages in the proofs are official moves of the embedded Heegaard diagrams of the
stages: all isotopies, the moves of circles that keep the complex structure of the surface, and the
standard stabilisations. They are enough: moves of stages join any two stages.

## Main definitions

* `Published2.Links.DiagramStage.IsStandardMove`: these official moves.

## Main statements

* `Published2.Links.DiagramStage.isElementaryStep_iff`: the moves of stages forwards.
* `Published2.Links.DiagramStage.isStep_iff`, `Published2.Links.DiagramStage.areJoined`: the moves
  of stages in both directions.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.DiagramStage

open HeegaardDiagram

variable {M : Canon.ClosedOrientedManifold 3}

/-- The embedded diagram `D'` comes from `D` by an isotopy, by an official move of the circles that
keeps the complex structure of the surface, or by a standard stabilisation. -/
def IsStandardMove {o : Manifold.Orientation (𝓡 3) M.carrier} (D D' : EmbeddedDiagram o) : Prop :=
  D.IsAmbientIsotopic ∅ D' ∨
    (D.IsCircleMove D' ∧ ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface,
      D'.inclusion ∘ e = D.inclusion) ∨
    IsStandardStabilisation D D'

/-- The standard moves are official elementary moves. -/
theorem IsStandardMove.isElementaryMove {o : Manifold.Orientation (𝓡 3) M.carrier}
    {D D' : EmbeddedDiagram o} (h : IsStandardMove D D') : D.IsElementaryMove ∅ D' :=
  h.imp_right (.imp And.left (·.isLocalStabilisation))

variable [ConnectedSpace M.carrier] {A B : MOV.Stage M}

/-- **Moves forwards.** One stage comes from another by an elementary move of the proofs exactly
when its embedded diagram comes from that of the other by a standard move. -/
theorem isElementaryStep_iff (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) :
    A.IsElementaryStep B ↔ IsStandardMove (ofStage A hA) (ofStage B hB) :=
  or_congr (isCarried_iff hA hB) (or_congr (isCircleStep_iff hA hB) (isBendStep_iff hA hB))

/-- **Moves in both directions.** Two stages differ by a move of the proofs exactly when a standard
move leads from the embedded diagram of one of them to that of the other. -/
theorem isStep_iff (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) :
    A.IsStep B ↔ IsStandardMove (ofStage A hA) (ofStage B hB) ∨
      IsStandardMove (ofStage B hB) (ofStage A hA) :=
  or_congr (isElementaryStep_iff hA hB) (isElementaryStep_iff hB hA)

/-- A move of stages is an official move of their embedded diagrams. -/
theorem isEmbeddedMove_of_isStep (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side)
    (h : A.IsStep B) : (ofStage A hA).IsEmbeddedMove ∅ (ofStage B hB) :=
  ((isStep_iff hA hB).1 h).imp (·.isElementaryMove) (·.isElementaryMove)

/-- **Moves of stages are enough.** They join any two stages, so that each official move between the
embedded diagrams of stages is a sequence of moves of stages. -/
theorem areJoined (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) :
    MOV.Stage.AreJoined (fun _ => True) A B := by
  have h := MOV.Stage.isInvariant_isAdmissible.areJoined_ofDiagram (Q := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) A.k_eq_one (A.isComplexHeegaardDiagram hA)
    B.k_eq_one (B.isComplexHeegaardDiagram hB) trivial trivial
  have hs : ∀ {C : MOV.Stage M} (hC : MOV.IsSide C.side),
      .ofDiagram C.k_eq_one (C.isComplexHeegaardDiagram hC) = C := fun hC =>
    congrArg Subtype.val (equiv.left_inv ⟨_, hC⟩)
  rwa [hs hA, hs hB] at h

end Published2.Links.DiagramStage
