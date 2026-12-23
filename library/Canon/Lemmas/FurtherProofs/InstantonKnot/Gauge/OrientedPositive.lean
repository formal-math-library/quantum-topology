/-
Oriented frames of two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# Oriented frames of another metric

Frames which are positive with respect to oriented frames are oriented.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.of_isPositive`
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.InstantonKnot

/-- The frames of another metric which are positive with respect to the given ones. -/
theorem MetricFrame.IsOriented.of_isPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}
    {o : Manifold.Orientation I M} (h : T.IsOriented o) (h' : T.IsPositive T' (.refl M)) :
    T'.IsOriented o := by
  obtain ⟨rfl, h1⟩ := h
  refine ⟨rfl, fun x => ?_⟩
  obtain ⟨B, hB, hB'⟩ := h'.symm.exists_matrix x (mem_univ x)
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (frameSign_sum_smul (h1 x) hB)
  exact (congrArg (fun L : E →L[ℝ] E => L (T'.frame i x)) (mfderiv_id (I := I) (x := x))).symm.trans
    (hB' i)

end FurtherProofs.InstantonKnot
