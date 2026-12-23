/-
Two classes of vector fields without zeros on the product of the sphere and the circle.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree

/-!
# The radial field on `S² × S¹` and its opposite

The degree of a field with the projection to the circle is the same for homologous fields.  For
the radial field it is positive, and for the opposite field it is the opposite number, so the two
fields are not homologous and the manifold has at least two `Spin^c` structures, exchanged by
conjugation.

## Main results

* `FloerTheory.SphereCircleClasses.connectedSpace`: the product is connected.
* `FloerTheory.SphereCircleClasses.not_homologous_neg`: the field is not homologous to its opposite.
-/

open scoped Manifold ContDiff
open Manifold HeegaardFloer.SphereCircleModel SeibergWitten

noncomputable section

namespace FloerTheory.SphereCircleClasses

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The product of the sphere and the circle is connected. -/
theorem connectedSpace : ConnectedSpace Space := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast)
        0 zero_le_one)
  infer_instance

/-- The area components of the direction of the opposite field are the opposite ones. -/
theorem areaComponent_direction_neg (i j : Fin 3) (p : Space) :
    areaComponent frame (direction isLocalFrameOn_frame (fun q => -radialField q)) i j p =
      -areaComponent frame (direction isLocalFrameOn_frame radialField) i j p := by
  have h : direction isLocalFrameOn_frame (fun q => -radialField q) =
      -direction isLocalFrameOn_frame radialField := by
    funext q k
    simp [direction]
  have hd : ∀ k, frameDeriv frame k (-direction isLocalFrameOn_frame radialField) p =
      -frameDeriv frame k (direction isLocalFrameOn_frame radialField) p := fun k => by
    unfold frameDeriv
    rw [mfderiv_neg]
    rfl
  rw [h]
  simp only [areaComponent, hd, Pi.neg_apply]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The degree with the projection to the circle changes sign with the radial field. -/
theorem degree_neg_radialField :
    IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1)
        (fun p => -radialField p) =
      -IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1) radialField := by
  borelize Space
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame (fun _ => rfl)
      (contMDiff_circlePow 1) isLocalFrameOn_frame radialField contMDiff_radialField
      radialField_ne_zero,
    integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame (fun _ => rfl)
      (contMDiff_circlePow 1) isLocalFrameOn_frame (fun p => -radialField p)
      contMDiff_radialField.neg_section fun p => neg_ne_zero.2 (radialField_ne_zero p),
    ← mul_neg, ← MeasureTheory.integral_neg]
  refine congrArg ((4 * Real.pi)⁻¹ * ·)
    (MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun p => ?_))
  show _ = -_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [areaComponent_direction_neg, mul_neg]

/-- The radial field is not homologous to its opposite. -/
theorem not_homologous_neg :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) radialField fun p => -radialField p := by
  intro h
  borelize Space
  have : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨c, hc, hdeg⟩ := exists_pos_degree_radialField
  have e : IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1) radialField =
      IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1)
        fun p => -radialField p :=
    integral_wedgeOne_halfChernForm_eq_of_homologous orientation isLocalFrameOn_frame
      (fun _ => rfl) (contMDiff_circlePow 1) (fun p => Circle.norm_coe _) contMDiff_radialField
      radialField_ne_zero contMDiff_radialField.neg_section
      (fun p => neg_ne_zero.2 (radialField_ne_zero p)) h
  rw [degree_neg_radialField, hdeg] at e
  simp at e
  linarith

end FloerTheory.SphereCircleClasses
