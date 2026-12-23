/-
The old piece of the sewn surface as a map of real surfaces.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The old piece

The inclusion of the old piece in the sewn surface and its inverse are the identity in the charts
of the two surfaces, so their derivatives are the identity and they preserve orientation.

## Main results

* `FloerTheory.AbsoluteGrading.mfderiv_oldMap`, `FloerTheory.AbsoluteGrading.mfderiv_oldMap_symm`:
  the derivatives.
* `FloerTheory.AbsoluteGrading.isOrientationPreservingOn_oldMap`: the orientation.
-/

open Set Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (C : BoundaryCoordinates X 1) {x : X}

/-- The old piece is of class `C^1` over the reals, both ways. -/
theorem contMDiffOn_oldMap_real :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (oldMap C) (oldMap C).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (oldMap C).symm (oldMap C).target :=
  ⟨fun y hy => ⟨((contMDiffOn_oldMap C).1 y hy).1,
      ((contMDiffOn_oldMap C).1 y hy).2.restrict_scalars ℝ |>.of_le le_top⟩,
    fun y hy => ⟨((contMDiffOn_oldMap C).2 y hy).1,
      ((contMDiffOn_oldMap C).2 y hy).2.restrict_scalars ℝ |>.of_le le_top⟩⟩

/-- The derivative of the inclusion is the identity. -/
theorem mfderiv_oldMap (hx : x ∈ (oldMap C).source) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap C) x : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap C) x :=
    ((contMDiffOn_oldMap_real C).1.contMDiffAt
      ((oldMap C).open_source.mem_nhds hx)).mdifferentiableAt one_ne_zero
  simp only [mfderiv, hd, writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
  have hx' := mem_chart_source ℂ x
  have h := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hx')
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hx'),
    h.eventually_mem ((oldMap C).open_source.mem_nhds
      (by rwa [(chartAt ℂ x).left_inv hx']))] with w hw hs
  simp [chartAt_oldMap C hx, (oldMap C).left_inv hs, (chartAt ℂ x).right_inv hw]

/-- The derivative of its inverse is the identity. -/
theorem mfderiv_oldMap_symm (hx : x ∈ (oldMap C).source) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap C).symm (oldMap C x) : ℂ →L[ℝ] ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hx' := (oldMap C).map_source hx
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap C).symm (oldMap C x) :=
    ((contMDiffOn_oldMap_real C).2.contMDiffAt
      ((oldMap C).open_target.mem_nhds hx')).mdifferentiableAt one_ne_zero
  simp only [mfderiv, hd, writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
  rw [(oldMap C).left_inv hx]
  have hs := mem_chart_source ℂ x
  have hval : chartAt ℂ (oldMap C x) (oldMap C x) = chartAt ℂ x x := by
    simp [chartAt_oldMap C hx, (oldMap C).left_inv hx]
  rw [hval]
  have h := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hs)
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hs),
    h.eventually_mem ((oldMap C).open_source.mem_nhds
      (by rwa [(chartAt ℂ x).left_inv hs]))] with w hw hs'
  simp [chartAt_oldMap C hx, (oldMap C).left_inv hs', (chartAt ℂ x).right_inv hw]

/-- The inclusion preserves orientation. -/
theorem isOrientationPreservingOn_oldMap :
    IsOrientationPreservingOn (oldMap C) (oldMap C).source := fun y hy => by
  rw [mfderiv_oldMap C hy]
  exact one_pos.trans_eq LinearMap.det_id.symm

end FloerTheory.AbsoluteGrading

end
