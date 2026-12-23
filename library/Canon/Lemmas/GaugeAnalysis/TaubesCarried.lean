import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.PlaneFields

/-!
# Carried right-hand sides are normal

Along translates of the hyperboloid plane, whose normal planes are not the contact planes, a
right-hand side of a cylinder carried to an end takes normal values, as the admitted right-hand
sides of the normal operator must.

## Main results

* `GaugeAnalysis.TaubesOrientation.normalPart_carryTarget`
-/

noncomputable section

open scoped Manifold ContDiff
open FarFloer.Taubes FarFloer.Taubes.HyperboloidPlane EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

namespace GaugeAnalysis.TaubesOrientation

/-- **A carried right-hand side takes normal values** at every point of a translate of the plane
off the punctures, for every end, shift and form on the cylinder. -/
theorem normalPart_carryTarget {ι : Type*} {u : ι → Parametrisation Space3}
    (P : ∀ k, PlaneChart (u k)) (d : OrientationData form adaptedStructure) (lab : EndLabels u)
    (e : Σ k, (u k).Domain) (shift : ℝ) (f : CylinderField) {z : (u e.1).Domain}
    (hz : z ∈ (u e.1).interior) (h : ℂ) :
    normalPart form adaptedStructure (u e.1) z (lab.carryTarget d e shift f e.1 z h) =
      lab.carryTarget d e shift f e.1 z h := by
  classical
  obtain ⟨c, H⟩ := (P e.1).isPlaneCoordinate z hz
  simp only [EndLabels.carryTarget, Function.update_self]
  split_ifs with hz'
  · rw [ContinuousLinearMap.comp_apply, H.normalPart_eq_planeVector, H.normalPart_eq_planeVector,
      coefficient_planeVector]
  · simp

end GaugeAnalysis.TaubesOrientation

end
