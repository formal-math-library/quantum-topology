/-
The distance of smooth monopole fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound

/-!
# Distances of smooth pairs

## Main results

* `FurtherProofs.MonopoleKnot.fieldNorm_sub_comm`: the distance is symmetric.
* `FurtherProofs.MonopoleKnot.fieldNorm_sub_le`: the triangle inequality.
* `FurtherProofs.MonopoleKnot.eq_of_fieldNorm_sub_le_zero`: pairs at distance zero are equal.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {x y w : MonopoleFloer.Field Y}

/-- The norm of order zero is the smallest one. -/
theorem fieldNorm_zero_le (k : ℕ) (x : MonopoleFloer.Field Y) :
    fieldNorm e 0 x ≤ fieldNorm e k x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by simp))
    fun l _ _ => integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
      (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hx : IsSmoothField x) (hy : IsSmoothField y) (hw : IsSmoothField w)
include he hx hy

/-- The distance is symmetric. -/
theorem fieldNorm_sub_comm (k : ℕ) : fieldNorm e k (x - y) = fieldNorm e k (y - x) := by
  have h := fieldNorm_smul he k (x := x - y) ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩ (-1)
  rwa [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul, eq_comm] at h

include hw in
/-- The triangle inequality. -/
theorem fieldNorm_sub_le (k : ℕ) :
    fieldNorm e k (x - w) ≤ fieldNorm e k (x - y) + fieldNorm e k (y - w) := by
  have h := fieldNorm_add_le he k (x := x - y) (y := y - w) ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
    ⟨hy.1.sub hw.1, hy.2.sub hw.2⟩
  rwa [sub_add_sub_cancel] at h

/-- Smooth pairs at distance zero are equal. -/
theorem eq_of_fieldNorm_sub_le_zero {k : ℕ} (h : fieldNorm e k (x - y) ≤ 0) : x = y := by
  have hxy : IsSmoothField (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  refine sub_eq_zero.1 (eq_zero_of_fieldInner_self he hxy (abs_nonpos_iff.1 ?_))
  refine (abs_fieldInner_le he hxy hxy).trans
    (mul_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _))
  exact (fieldNorm_zero_le k _).trans h

end FurtherProofs.MonopoleKnot
