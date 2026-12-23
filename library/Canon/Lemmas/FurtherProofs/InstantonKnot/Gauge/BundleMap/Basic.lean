/-
First lemmas: maps of bundles.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap

/-!
# Maps of bundles: first lemmas
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The coefficients of combinations of the frame are unique. -/
theorem MetricFrame.eq_of_sum_smul_frame_eq {n : ℕ} (T : MetricFrame I M n) {x : M}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, ∑ l, A i l • T.frame l x = ∑ l, B i l • T.frame l x) : A = B := by
  set R := T.turn (T.index x) x
  have hR : Rᵀ * R = 1 := transpose_mul_of_mem (T.turn_mem _ x)
  have h1 (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      ∑ l, (A * Rᵀ) i l • ∑ p, R l p • T.frame p x = ∑ l, A i l • T.frame l x := by
    rw [← sum_mul_smul, Matrix.mul_assoc, hR, mul_one]
  have h2 : A * Rᵀ = B * Rᵀ :=
    eq_of_sum_smul_eq ((T.isLocalFrameOn (T.index x)).linearIndependent (T.mem_source_index x))
      fun i => (h1 A i).trans ((h i).trans (h1 B i).symm)
  have h3 := congrArg (· * R) h2
  simpa only [Matrix.mul_assoc, hR, mul_one] using h3

end FurtherProofs.InstantonKnot
