/-
The piece of the torus in the sewn surface as a map of real surfaces.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.OldPiece
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# The piece of the torus

The inclusion of the piece of the torus in the sewn surface is holomorphic, so it preserves
orientation.  Off the coordinate at the puncture it is the identity in the charts of the two
surfaces, so its derivative and that of its inverse are the identity there.

## Main results

* `FurtherProofs.NeckTriangles.mfderiv_newMap`: the derivatives.
* `FurtherProofs.NeckTriangles.isOrientationPreservingOn_newMap`: the orientation.
-/

open Set Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (C : BoundaryCoordinates X 1)

/-- The piece of the torus is of class `C^1` over the reals, both ways. -/
theorem contMDiffOn_newMap_real :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (newMap C) (newMap C).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (newMap C).symm (newMap C).target :=
  ⟨fun y hy => ⟨((contMDiffOn_newMap C).1 y hy).1,
      ((contMDiffOn_newMap C).1 y hy).2.restrict_scalars ℝ |>.of_le le_top⟩,
    fun y hy => ⟨((contMDiffOn_newMap C).2 y hy).1,
      ((contMDiffOn_newMap C).2 y hy).2.restrict_scalars ℝ |>.of_le le_top⟩⟩

/-- The inclusion preserves orientation. -/
theorem isOrientationPreservingOn_newMap :
    IsOrientationPreservingOn (newMap C) (newMap C).source := fun _ hy =>
  BP.det_mfderiv_pos_of_complex
    (((contMDiffOn_newMap C).1.contMDiffAt ((newMap C).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp))
    (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      ⟨(contMDiffOn_newMap C).1.mdifferentiableOn (by simp),
        (contMDiffOn_newMap C).2.mdifferentiableOn (by simp)⟩ hy)

/-- Off the coordinate at the puncture the derivatives of the inclusion and of its inverse are the
identity. -/
theorem mfderiv_newMap (hC : (C.coord 0).target = ball 0 4) {y : AngleTorus}
    (hy : y ∉ (torusCoordinates.coord 0).source) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap C) y : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap C).symm (newMap C y) : ℂ →L[ℝ] ℂ) =
        ContinuousLinearMap.id ℝ ℂ := by
  have hys : y ∈ (newMap C).source := by
    rw [newMap_source C hC]
    exact notMem_small_disc torusCoordinates hy
  have hyc := mem_chart_source ℂ y
  have hval : chartAt ℂ (newMap C y) (newMap C y) = chartAt ℂ y y := by
    simp [chartAt_newMap C hC hy, (newMap C).left_inv hys]
  have hnhd : ∀ᶠ w in 𝓝 (chartAt ℂ y y), w ∈ (chartAt ℂ y).target ∧
      (chartAt ℂ y).symm w ∈ (newMap C).source := by
    have h := (chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source hyc)
    exact ((chartAt ℂ y).open_target.eventually_mem ((chartAt ℂ y).map_source hyc)).and
      (h.eventually_mem ((newMap C).open_source.mem_nhds (by rwa [(chartAt ℂ y).left_inv hyc])))
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap C) y :=
    ((contMDiffOn_newMap_real C).1.contMDiffAt
      ((newMap C).open_source.mem_nhds hys)).mdifferentiableAt one_ne_zero
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap C).symm (newMap C y) :=
    ((contMDiffOn_newMap_real C).2.contMDiffAt ((newMap C).open_target.mem_nhds
      ((newMap C).map_source hys))).mdifferentiableAt one_ne_zero
  constructor
  · simp only [mfderiv, hd, writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
    filter_upwards [hnhd] with w hw
    simp [chartAt_newMap C hC hy, (newMap C).left_inv hw.2, (chartAt ℂ y).right_inv hw.1]
  · simp only [mfderiv, hd', writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
    rw [(newMap C).left_inv hys, hval]
    filter_upwards [hnhd] with w hw
    simp [chartAt_newMap C hC hy, (newMap C).left_inv hw.2, (chartAt ℂ y).right_inv hw.1]

end FurtherProofs.NeckTriangles

end
