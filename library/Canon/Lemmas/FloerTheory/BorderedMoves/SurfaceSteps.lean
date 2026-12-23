/-
The moves of bordered diagrams which keep the genus.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps

/-!
# Moves on a fixed surface

Isotopies and slides of curves are the moves that keep the surface; the stabilisation is the
remaining one.  Diagrams may be joined by these moves alone.

## Main definitions

* `FloerTheory.BorderedMoves.IsSurfaceStep`: a move other than a stabilisation.
* `FloerTheory.BorderedMoves.IsJoinedOnSurface`: chains of such moves through provincially
  admissible diagrams.
-/

open BorderedFloer

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A move which keeps the surface: an isotopy or a slide of curves. -/
def IsSurfaceStep (H H' : AnalyticBorderedDiagram Z) : Prop :=
  IsBetaIsotopy H H' ∨ IsAlphaIsotopy H H' ∨ IsBetaSlide H H' ∨ IsAlphaSlide H H' ∨ IsArcSlide H H'

/-- Isotopies, slides and their inverses lead from the first diagram to the second through
provincially admissible diagrams. -/
def IsJoinedOnSurface (H H' : AnalyticBorderedDiagram Z) : Prop :=
  Relation.ReflTransGen
    (fun A B => B.IsProvinciallyAdmissible ∧ (IsSurfaceStep A B ∨ IsSurfaceStep B A)) H H'

variable {H H' : AnalyticBorderedDiagram Z}

/-- A move which keeps the surface is a move. -/
theorem IsSurfaceStep.isStep (h : IsSurfaceStep H H') : IsStep H H' :=
  h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))

/-- Diagrams joined on one surface are joined. -/
theorem IsJoinedOnSurface.isJoined (h : IsJoinedOnSurface H H') : IsJoined H H' :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.imp IsSurfaceStep.isStep IsSurfaceStep.isStep⟩)
    _ _ h

end FloerTheory.BorderedMoves

end
