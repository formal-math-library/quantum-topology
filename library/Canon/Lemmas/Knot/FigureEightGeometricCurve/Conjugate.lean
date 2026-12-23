/-
The surface of the figure-eight knot with a conjugated chart.
-/
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Family

/-!
# A further, antiholomorphic chart

Adding the complex conjugate of the preferred chart at the complete structure to the atlas of the
surface gives a charted space that is not a complex manifold.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold

namespace Knot.FigureEightSurface

/-- The surface with the conjugate of one chart as a further chart. -/
@[reducible] def conjugateChartedSpace : ChartedSpace ℂ Surface where
  atlas := insert ((chartAt ℂ complete).trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph)
    (atlas ℂ Surface)
  chartAt := chartAt ℂ
  mem_chart_source := mem_chart_source ℂ
  chart_mem_atlas x := Set.mem_insert_of_mem _ (chart_mem_atlas ℂ x)

/-- It is not a complex manifold: conjugation is not complex differentiable. -/
theorem not_isManifold_conjugate :
    ¬@IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (⊤ : WithTop ℕ∞) Surface _ conjugateChartedSpace := by
  intro h
  set e := chartAt ℂ complete
  set e' := e.trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph
  have h' := (mem_groupoid_of_pregroupoid.1
    (@HasGroupoid.compatible ℂ _ Surface _ conjugateChartedSpace _ h.toHasGroupoid e e'
      (Set.mem_insert_of_mem _ (chart_mem_atlas ℂ complete)) (Set.mem_insert _ _))).1
  set z := e complete
  have hz : e.target ∈ 𝓝 z := e.open_target.mem_nhds (mem_chart_target ℂ complete)
  have hd : DifferentiableAt ℂ (starRingEnd ℂ) z := by
    refine ((h'.contDiffAt (x := z) ?_).differentiableAt (by simp)).congr_of_eventuallyEq ?_
    · refine Filter.mem_of_superset hz fun w hw => ?_
      simp [e', hw, e.map_target hw]
    · filter_upwards [hz] with w hw
      simp [e', e.right_inv hw]
  have e0 := (hd.hasFDerivAt.restrictScalars ℝ).unique (Complex.conjCLE.hasFDerivAt (x := z))
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e0
  have eI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) e0
  simp at e1 eI
  rw [e1] at eI
  have := congrArg Complex.im eI
  simp at this
  norm_num at this

end Knot.FigureEightSurface

end
