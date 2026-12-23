/-
Derivatives of maps between rotated frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Derivatives in rotated frames

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_mul_of_frame_eq`: the matrix of the
  derivative of a map for other frames of both manifolds.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ} {T T₁ : MetricFrame I M n}
  {T' T₁' : MetricFrame J N n} {f : M → N} {x : M} {R R' : Matrix (Fin n) (Fin n) ℝ}

/-- **The derivative of a map in other frames.** -/
theorem derivMatrix_mul_of_frame_eq (h : ∀ i, T₁.frame i x = ∑ l, R i l • T.frame l x)
    (h' : ∀ i, T₁'.frame i (f x) = ∑ l, R' i l • T'.frame l (f x)) :
    T₁.derivMatrix T₁' f x * R' = R * T.derivMatrix T' f x := by
  refine T'.eq_of_sum_smul_frame_eq (x := f x) fun i => ?_
  rw [sum_mul_smul, sum_mul_smul]
  simp only [← h']
  refine (mfderiv_frame_eq_sum T₁ T₁' f x i).symm.trans ?_
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul (mfderiv I J f x) _ _).trans
    (congrArg (_ • ·) (mfderiv_frame_eq_sum T T' f x l))

end FurtherProofs.InstantonKnot.MetricFrame
