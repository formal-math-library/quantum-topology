import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Admissible stages and admissible diagrams

A stage `A` of the moves between Heegaard diagrams is admissible for a flavour and a `Spin^c`
structure in the sense of the proofs when its handlebody is a side of a Heegaard splitting and its
circles and basepoint satisfy the condition of the flavour.  The official condition
`HeegaardFloer.AnalyticDiagram.IsAdmissibleFor` is about diagrams with analytic data.  Such a
diagram lies over every stage at a side, and the two conditions agree on it.

## Main results

* `Published2.Links.StageAdmissible.isAdmissibleFor_iff_exists`,
  `Published2.Links.StageAdmissible.isAdmissibleFor_iff_forall`: a stage is admissible exactly when
  it is at a side and one official diagram over it is admissible, or all of them are.
-/

open FloerAnalysis HeegaardFloer
open FurtherProofs.RationalSurgery.HeegaardFloer
open FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
open scoped Manifold

namespace Published2.Links.StageAdmissible

variable {M : Canon.ClosedOrientedManifold 3} (f : Flavour)
  (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : MOV.Stage M)

/-- **Admissible stages.** A stage is admissible exactly when it is at a side and an official
diagram over it is admissible. -/
theorem isAdmissibleFor_iff_exists :
    IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s A ↔
      MOV.IsSide A.side ∧ ∃ D, IsDiagramOverStage D A ∧ D.IsAdmissibleFor f s := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hA, D, hD, h⟩ => (hD.isAdmissibleFor_iff hA).1 h⟩
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A h.1
  exact ⟨D, hD, (hD.isAdmissibleFor_iff h.1).2 h⟩

/-- A stage is admissible exactly when it is at a side and all official diagrams over it are
admissible. -/
theorem isAdmissibleFor_iff_forall :
    IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s A ↔
      MOV.IsSide A.side ∧ ∀ D, IsDiagramOverStage D A → D.IsAdmissibleFor f s := by
  refine ⟨fun h => ⟨h.1, fun D hD => (hD.isAdmissibleFor_iff h.1).2 h⟩, fun ⟨hA, h⟩ => ?_⟩
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A hA
  exact (hD.isAdmissibleFor_iff hA).1 (h D hD)

end Published2.Links.StageAdmissible
