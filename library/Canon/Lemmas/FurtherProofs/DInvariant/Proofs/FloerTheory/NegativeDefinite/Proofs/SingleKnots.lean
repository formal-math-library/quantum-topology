import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Towers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TraceAttains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.Inputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Inputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.KnotWindows
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs

/-!
# The properties of both correction terms from an absolute grading

The invariance of Floer homology matches the steps between stages, the towers over the field
with two elements give rational towers, a knot that enlarges the order of the first homology has
windows of turns, one that keeps it is two knots that change it, and very negative twists of a
tube have traces that attain.  So both correction terms have what the bound for negative definite
fillings and the monotonicity along rational homology cobordisms ask of single knots.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.haveMatchedHomologies_plus_of_step`: steps
  match the plus homologies.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasRationalTowers`: the rational towers.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.knotInputs_of_grading`: the properties,
  given an absolute grading. -/

open scoped Manifold ContDiff

open HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- A step between stages matches the plus homologies of its two ends. -/
theorem haveMatchedHomologies_plus_of_step {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (A B : AnalyticDiagram o)
    (h : IsStageStep { carrier := Y, orientation := o.toOther } .plus t A B) :
    HaveMatchedHomologies A B .plus t :=
  @haveMatchedHomologies_of_step { carrier := Y, orientation := o.toOther } ‹_› .plus t A B h

/-- A rational homology sphere has rational towers. -/
theorem hasRationalTowers (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    HasRationalTowers M.orientation t :=
  RationalTower.hasRationalTowers_of_two hM fun D hg =>
    AnalyticDiagram.holdsForGenericPath_mono (MirrorDegree.haveInfinityTowers D t hM hg)
      fun _ hJ => hJ.2

/-- **The properties of both correction terms**, granted an absolute grading. -/
theorem knotInputs_of_grading (hdef : ∃ deg, IsAbsoluteGrading deg) :
    KnotInputs integralCorrectionTerms (fun M => Manifold3.firstHomologyOrder M.carrier) ∧
      KnotInputs modTwoCorrectionTerms (fun M => Manifold3.firstHomologyOrder M.carrier) :=
  knotInputs_of_knots hdef MirrorDegree.haveInfinityTowers
    (fun o _ => haveMatchedHomologies_plus_of_step o)
    (fun _ _ W hM hN hW h1 hlt t => exists_knotWindows hdef MirrorDegree.haveInfinityTowers W hM hN
      hW h1 hlt t)
    exists_keep_of_hasTwoHandles
    fun δ hδ htwo => raises_oneTwo_of_attains (fun M t hM => by
      rcases hδ with rfl | rfl
      · exact (existsUnique_integralCorrectionTerms hasRationalTowers
          (fun o _ => haveMatchedHomologies_plus_of_step o) hdef M t hM).exists
      · exact (existsUnique_modTwoCorrectionTerms hdef M t hM).exists) htwo
      (exists_attainingTraces (fun _ hM => hasIntegralTowers_of_steps hasRationalTowers
        (fun o _ => haveMatchedHomologies_plus_of_step o) hM) hδ)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
