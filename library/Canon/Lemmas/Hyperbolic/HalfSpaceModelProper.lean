/-
Closed balls of the upper half-space model of hyperbolic space are compact.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The upper half-space model is a proper metric space

A closed ball of radius `r` about a point `x` of the upper half-space `Uⁿ⁺¹`, for the hyperbolic
distance, lies in the Euclidean ball of radius `xₙ (exp r - 1)` about `x` and above the height
`xₙ exp (-r)`, so it is compact.

## Main results

* `Hyperbolic.HalfSpaceModel.norm_sub_le_height_mul_exp_dist`:
  `|x - y| ≤ xₙ (exp d(x, y) - 1)`.
* `Hyperbolic.HalfSpaceModel.height_mul_exp_neg_dist_le`: `xₙ exp (-d(x, y)) ≤ yₙ`.
* `Hyperbolic.HalfSpaceModel.instProperSpace`: closed balls are compact.
-/

open Metric Set

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The Euclidean distance of two points of the upper half-space is bounded by their hyperbolic
distance `d` and the height of the first: `|x - y| ≤ xₙ (exp d - 1)`. -/
theorem norm_sub_le_height_mul_exp_dist (x y : HalfSpaceModel n) :
    ‖x.1 - y.1‖ ≤ x.height * (Real.exp (dist x y) - 1) := by
  have h := HalfSpaceModelAux.norm_sub_le_mul_exp_rawDist
    (e := EuclideanSpace.single (Fin.last n) (1 : ℝ)) (by simp) (x := x.1) (y := y.1)
    (by rw [inner_single_last]; exact x.2) (by rw [inner_single_last]; exact y.2)
  simp only [HalfSpaceModelAux.rawDist, inner_single_last] at h
  exact h

/-- The height of a point at hyperbolic distance `d` from `x` is at least `xₙ exp (-d)`. -/
theorem height_mul_exp_neg_dist_le (x y : HalfSpaceModel n) :
    x.height * Real.exp (-dist x y) ≤ y.height := by
  have hy : 0 < y.height := y.2
  have h1 := norm_sub_le_height_mul_exp_dist y x
  have h2 : x.height - y.height ≤ ‖y.1 - x.1‖ := by
    have h3 : |inner ℝ (x.1 - y.1) (EuclideanSpace.single (Fin.last n) (1 : ℝ))| ≤
        ‖x.1 - y.1‖ * ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    rw [inner_single_last, PiLp.sub_apply] at h3
    have h4 : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
    rw [h4, mul_one, norm_sub_rev] at h3
    exact (le_abs_self _).trans h3
  have h5 : x.height ≤ y.height * Real.exp (dist x y) := by
    rw [dist_comm] at h1
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h5

/-- The upper half-space with its hyperbolic distance is a proper metric space: closed balls are
compact. -/
instance instProperSpace : ProperSpace (HalfSpaceModel n) := by
  refine ⟨fun x r => ?_⟩
  have hx : 0 < x.height := x.2
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    closedBall x.1 (x.height * (Real.exp r - 1)) ∩
      {y | x.height * Real.exp (-r) ≤ y (Fin.last n)} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous)
  have hKsub : K ⊆ range (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) := by
    rintro y ⟨-, hy⟩
    exact ⟨⟨y, lt_of_lt_of_le (mul_pos hx (Real.exp_pos _)) hy⟩, rfl⟩
  have hpre : IsCompact (Subtype.val ⁻¹' K : Set (HalfSpaceModel n)) :=
    (isOpenEmbedding_val.isInducing.isCompact_preimage_iff hKsub).2 hKc
  refine hpre.of_isClosed_subset isClosed_closedBall fun y hy => ?_
  have hd : dist x y ≤ r := by
    rw [dist_comm]
    exact mem_closedBall.1 hy
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    refine (norm_sub_le_height_mul_exp_dist x y).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 hd) 1) hx.le
  · refine le_trans ?_ (height_mul_exp_neg_dist_le x y)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hd)) hx.le

end Hyperbolic.HalfSpaceModel

end
