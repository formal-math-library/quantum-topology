/-
A third class of vector fields without zeros on the product of the sphere and the circle.
-/
import Canon.Lemmas.FloerTheory.SphereCircleClasses

/-!
# The constant field on `S² × S¹`

The first field of the frame has constant direction, so its degree with the projection to the
circle is zero.  It is therefore homologous neither to the radial field nor to the opposite of
that field, whose degrees are a positive number and its opposite: the product of the sphere and
the circle has at least three `Spin^c` structures.

## Main results

* `FloerTheory.SphereCircleClasses.not_homologous_frame`: the constant field is not homologous to
  the radial field.
* `FloerTheory.SphereCircleClasses.not_homologous_neg_frame`: nor to its opposite.
-/

open scoped Manifold ContDiff
open Set Manifold HeegaardFloer.SphereCircleModel SeibergWitten

noncomputable section

namespace FloerTheory.SphereCircleClasses

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The fields of the frame have no zero. -/
theorem frame_ne_zero (j : Fin 3) (p : Space) : frame j p ≠ 0 :=
  (linearIndependent_frame p).ne_zero j

/-- A field of the frame has constant direction. -/
theorem direction_frame (j : Fin 3) :
    direction isLocalFrameOn_frame (frame j) = fun _ => Pi.single j 1 := by
  funext p
  have h : ∀ i, isLocalFrameOn_frame.coeff i p (frame j p) = (Pi.single j 1 : Fin 3 → ℝ) i := by
    intro i
    rw [show frame j p = ∑ k, (Pi.single j 1 : Fin 3 → ℝ) k • frame k p by
      simp [Pi.single_apply, ite_smul]]
    exact isLocalFrameOn_frame.coeff_sum_smul (mem_univ p) _ i
  unfold direction
  simp only [h]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- The degree of a field of the frame with the projection to the circle is zero. -/
theorem degree_frame (j : Fin 3) :
    IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1) (frame j) = 0 := by
  borelize Space
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame (fun _ => rfl)
      (contMDiff_circlePow 1) isLocalFrameOn_frame (frame j) (contMDiff_frame j)
      (frame_ne_zero j)]
  have hd : ∀ k q, frameDeriv frame k (direction isLocalFrameOn_frame (frame j)) q = 0 :=
    fun k q => by
      rw [direction_frame]
      simp only [frameDeriv, mfderiv_const]
      rfl
  simp [areaComponent, hd]

/-- A field of the frame is homologous to no field of degree other than zero. -/
theorem not_homologous_of_degree_ne_zero (j : Fin 3) {u : ∀ p : Space, TangentSpace (𝓡 3) p}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun p => (⟨p, u p⟩ : TangentBundle (𝓡 3) Space))
    (hu0 : ∀ p, u p ≠ 0)
    (hd : IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow 1) u ≠ 0) :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) (frame j) u := by
  intro h
  borelize Space
  have : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  refine hd (Eq.trans (Eq.symm ?_) (degree_frame j))
  exact integral_wedgeOne_halfChernForm_eq_of_homologous orientation isLocalFrameOn_frame
    (fun _ => rfl) (contMDiff_circlePow 1) (fun p => Circle.norm_coe _) (contMDiff_frame j)
    (frame_ne_zero j) hu hu0 h

/-- The constant field is not homologous to the radial field. -/
theorem not_homologous_frame (j : Fin 3) :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) (frame j) radialField := by
  refine not_homologous_of_degree_ne_zero j contMDiff_radialField radialField_ne_zero ?_
  obtain ⟨c, hc, hdeg⟩ := exists_pos_degree_radialField
  rw [hdeg]
  simpa using hc.ne'

/-- The constant field is not homologous to the opposite of the radial field. -/
theorem not_homologous_neg_frame (j : Fin 3) :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) (frame j) fun p => -radialField p := by
  refine not_homologous_of_degree_ne_zero j contMDiff_radialField.neg_section
    (fun p => neg_ne_zero.2 (radialField_ne_zero p)) ?_
  obtain ⟨c, hc, hdeg⟩ := exists_pos_degree_radialField
  rw [degree_neg_radialField, hdeg]
  simpa using hc.ne'

end FloerTheory.SphereCircleClasses
