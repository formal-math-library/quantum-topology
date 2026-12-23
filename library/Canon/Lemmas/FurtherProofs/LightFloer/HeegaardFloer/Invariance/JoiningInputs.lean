/-
Lemmas of `JoiningInputs`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.CONT.Continuation.MemberJoining

/-!
# Inputs of the signs of continuation

The lemmas of `HeegaardFloer.Invariance.Proofs.JoiningInputs`
that the proofs of the Floer groups use.

## Main results

* `HeegaardFloer.AnalyticDiagram.isStraightJoining'`
-/

open scoped Manifold ContDiff

open Set FloerAnalysis FloerAnalysis.Orientation

open FloerAnalysis.AnalyticBridge (data)

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **A joining family of paths of the data is a straight tamed joining.** -/
theorem isStraightJoining' (hd : 0 < D.genus + 1 - 1) {J J' : D.StructurePath}
    {K : ℝ → D.StructurePath} {T : ℝ} (h : Continuation.IsPathJoining K J J' T)
    (hK : ∀ t, (data D hd).IsPath (K t)) :
    Continuation.IsStraightJoining' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K T where
  tamed t := D.isTamedPath (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := TorusChart.exists_straightening_lower
    (data D hd).toNearlySymmetricData (hK t) hz
  straightβ t _ hz := TorusChart.exists_straightening_upper
    (data D hd).toNearlySymmetricData (hK t) hz

end HeegaardFloer.AnalyticDiagram
