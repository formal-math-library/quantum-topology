import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Finger.Proofs.GuardedFinger
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.IsotopicMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.BendSteps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.SameStage
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.ThinExitLower
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.ThinExit

/-!
# Topological invariance of Heegaard Floer homology, proved

Admissible diagrams are joined by steps between stages, and every step matches the systems of
orientations with isomorphic homologies in each of the four flavours.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.haveMatchedHomologies_of_step`: one step.
-/

open Set Function Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.MOV

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}

/-- **A step between stages matches homologies**, in every flavour. -/
theorem haveMatchedHomologies_of_step (h : IsStageStep M f s X Y) :
    HaveMatchedHomologies X Y f s :=
  have hiso := stageMatched_of_isotopic_of_guardedFingers
    (o := _root_.Manifold.Orientation.ofOther M.orientation) (f := f) (s := s)
    fun _ hC => isGuardedFingerInvariant_stageMatched hC
  haveMatchedHomologies_of_isStageStep
    (fun _ _ _ hX hY hXA hYA => haveMatchedHomologies_of_sameStage hX hY hXA hYA)
    (fun _ _ _ _ hX hY hXA hYB hAB => haveMatchedHomologies_of_isCircleStep hiso
      (fun C _ _ _ _ g g' hg hg' hl hs => stageMatched_of_isSmoothHandleslide (hiso C)
        (isThinSlideMatched _ f s hg.1) g g' hg hg' hl hs)
      (fun C _ _ _ _ g g' hg hg' hl hs => stageMatched_of_isSmoothHandleslide_lower (hiso C)
        (isThinLowerSlideMatched _ f s hg.1) g g' hg hg' hl hs) hX hY hXA hYB hAB)
    HFInvariance.haveMatchedHomologies_of_isBendStep h

end FurtherProofs.DInvariant.FloerTheory

end
