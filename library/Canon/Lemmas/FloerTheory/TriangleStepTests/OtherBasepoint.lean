/-
The diagrams of the fingers with other basepoints.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriples
import Canon.Lemmas.FloerTheory.TriangleStepTests.ParallelCopies

/-!
# The fingers with other basepoints

The diagrams of the three-sphere with the finger of the longitude, respectively of the meridian, are
pointed here elsewhere than the standard diagram that the finger move starts from.  Nothing here
mentions steps.

## Main definitions and results

* `FloerAnalysis.FingerSteps.upperElsewhere`, `lowerElsewhere`: the diagrams.
* `FloerAnalysis.FingerSteps.basepoint_elsewhere_ne`: their basepoints.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace FingerSteps

open CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves StabilisationExample

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The diagram with the finger of the upper circle, pointed elsewhere. -/
abbrev upperElsewhere : AnalyticDiagram baseSphere.orientation :=
  diagramOn (FloerTheory.ParallelCopies.isDiagram_moved (γ := lowerCircle) (δ := upperCircle)
    (y := swap point) sphereTwist preserves_sphereTwist
    (image_torus _ fun x => (sq_add_sq_sphereTwist x).1) torusTwist sphereTwist_comp
    lowerBase.isDiagram)

/-- The diagram with the finger of the lower circle, pointed elsewhere. -/
abbrev lowerElsewhere : AnalyticDiagram baseSphere.orientation :=
  diagramOn (FloerTheory.ParallelCopies.isDiagram_moved (γ := lowerCircle) (δ := upperCircle)
    (y := point) sphereTwist' preserves_sphereTwist'
    (image_torus _ fun x => (sq_add_sq_sphereTwist x).2) torusTwist' sphereTwist'_comp
    upperBase.isDiagram)

/-- The basepoints are not those of the standard diagrams. -/
theorem basepoint_elsewhere_ne :
    upperElsewhere.inclusion upperElsewhere.basepoint ≠ upperBase.inclusion upperBase.basepoint ∧
      lowerElsewhere.inclusion lowerElsewhere.basepoint ≠
        lowerBase.inclusion lowerBase.basepoint := by
  have hinj := upperBase.isDiagram.complexStructure.isEmbedding.injective
  have h1 : (Circle.exp (-(π / 2)) : ℂ) ≠ (1 : Circle) := fun h => by
    have := congrArg Complex.re h
    simp [Circle.coe_exp] at this
  exact ⟨fun h => h1 (congrArg (fun q : AngleTorus => (q.2 : ℂ)) (hinj h)).symm,
    fun h => h1 (congrArg (fun q : AngleTorus => (q.1 : ℂ)) (hinj h)).symm⟩

end FingerSteps

end FloerAnalysis

end
