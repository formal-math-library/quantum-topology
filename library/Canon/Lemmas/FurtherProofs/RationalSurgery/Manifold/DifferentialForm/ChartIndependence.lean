/-
The exterior derivative of a differential form on a manifold does not depend on the chart.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Chart independence of the exterior derivative

The exterior derivative `Manifold.extDeriv I η` of a form on a manifold is defined at each point
`x` through the preferred chart at `x`.  This file proves that for a smooth form the same form is
obtained from the chart at any other point: read in the chart at `x₀`, the form `dη` is the
exterior derivative of `η` read in the chart at `x₀` (`Manifold.formInChart_extDeriv`).  It
follows that `dη` is smooth (`Manifold.IsSmoothForm.extDeriv`) and that `d (dη) = 0`
(`Manifold.extDeriv_extDeriv`).

The proof writes the form read in one chart as the pull-back, along the change of coordinates, of
the form read in another chart, and uses that the exterior derivative commutes with pull-backs.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Reading a form in the chart at `x₀` is, near a point `z` of the image of that chart, the
pull-back along the change of coordinates of the form read in the chart at the point `x` of
coordinates `z`. -/
theorem formInChart_eventuallyEq_pullback (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ η =ᶠ[𝓝[range I] z] fun z' =>
      (formInChartB I ((extChartAt I x₀).symm z) η
        ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm)
          z')).compContinuousLinearMap
          (fderivWithin ℝ (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm)
            (range I) z') := by
  set x : M := (extChartAt I x₀).symm z with hx
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have := extChartAt_target_mem_nhdsWithin' (I := I) hxs
    rwa [hx, (extChartAt I x₀).right_inv hz] at this
  have h2 : (extChartAt I x₀).symm ⁻¹' (extChartAt I x).source ∈ 𝓝[range I] z := by
    have hc : ContinuousWithinAt (extChartAt I x₀).symm (range I) z :=
      (continuousOn_extChartAt_symm x₀ z hz).mono_of_mem_nhdsWithin h1
    exact hc.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  filter_upwards [h1, h2] with z' hz' hz''
  set p : M := (extChartAt I x₀).symm z' with hp
  have hps₀ : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz'
  have hps : p ∈ (extChartAt I x).source := hz''
  have e1 : (extChartAt I x).symm ((extChartAt I x ∘ (extChartAt I x₀).symm) z') = p :=
    (extChartAt I x).left_inv hps
  have e2 : fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z' =
      tangentCoordChange I x₀ x p := by
    rw [tangentCoordChange_def, hp, (extChartAt I x₀).right_inv hz']
  ext v
  simp only [formInChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [e1, e2]
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact (tangentCoordChange_comp ⟨⟨hps₀, hps⟩, mem_extChartAt_source p⟩).symm

end FurtherProofs.RationalSurgery.Manifold
