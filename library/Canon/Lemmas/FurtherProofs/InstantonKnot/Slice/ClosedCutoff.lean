/-
Cut-offs on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed

/-!
# Cut-offs on closed manifolds

On a closed manifold the constant function is a cut-off.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.isSlowCutoff_one`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **On a closed manifold the constant function is a cut-off.** -/
theorem MetricFrame.isSlowCutoff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {n : ℕ}
    (T : MetricFrame I M n) : T.IsSlowCutoff fun _ _ => 1 where
  contMDiff _ := contMDiff_const
  hasCompactSupport _ := .of_compactSpace _
  abs_le_one _ _ := abs_one.le
  tendsto _ := tendsto_const_nhds
  tendsto_deriv i := by
    have h : frameDeriv T.frame i (fun _ : M => (1 : ℝ)) = 0 := funext fun x => by
      rw [frameDeriv, mfderiv_const]
      rfl
    simp [h]

end FurtherProofs.InstantonKnot
