/-
Balls and geodesics of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Mathlib.Analysis.Convex.Contractible

/-!
# Balls and geodesics of hyperbolic 3-space

In the coordinates of the upper half-space a ball of hyperbolic 3-space is a Euclidean ball, and
so it is convex there.

## Main results

* `Hyperbolic.UpperHalfSpace.ball_eq_preimage_toEuclid`: the hyperbolic ball of radius `r` about
  `(z, t)` is the Euclidean ball of radius `t sinh r` about `(z, t cosh r)`.
* `Hyperbolic.UpperHalfSpace.isPreconnected_ball_inter_ball`, `isPreconnected_ball`,
  `contractibleSpace_ball`: balls and intersections of two balls are connected, and balls are
  contractible.
* `Hyperbolic.UpperHalfSpace.exists_isometry_geodesic`: two points are joined by a geodesic.
-/

open Metric Set Real

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

open Geodesic

/-- The coordinate map to Euclidean space is open. -/
theorem isOpenMap_toEuclid : IsOpenMap toEuclid :=
  (WithLp.homeomorphProd 2 ℂ ℝ).symm.isOpenMap.comp isOpenEmbedding_coords.isOpenMap

/-- The coordinate map to Euclidean space is an embedding. -/
theorem isEmbedding_toEuclid : Topology.IsEmbedding toEuclid :=
  (WithLp.homeomorphProd 2 ℂ ℝ).symm.isEmbedding.comp isOpenEmbedding_coords.isEmbedding

/-- A ball of hyperbolic space is a Euclidean ball in the coordinates of the upper half-space:
the ball of radius `r` about `(z, t)` is the Euclidean ball of radius `t sinh r` about
`(z, t cosh r)`. -/
theorem ball_eq_preimage_toEuclid (p : UpperHalfSpace) {r : ℝ} (hr : 0 < r) :
    ball p r = toEuclid ⁻¹' ball
      (toEuclid (mk p.z (p.t * Real.cosh r) (mul_pos p.t_pos (Real.cosh_pos r))))
      (p.t * Real.sinh r) := by
  have hp := p.t_pos
  have hs : 0 < p.t * Real.sinh r := mul_pos hp (Real.sinh_pos_iff.2 hr)
  ext x
  have hx := x.t_pos
  rw [mem_ball, mem_preimage, mem_ball, dist_toEuclid, Real.sqrt_lt' hs]
  have h1 : dist x p < r ↔ Real.cosh (dist x p) < Real.cosh r := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hr]
  rw [h1, cosh_dist]
  simp only [mk_z, mk_t]
  have h2 : 1 + (Complex.normSq (x.z - p.z) + (x.t - p.t) ^ 2) / (2 * x.t * p.t) < Real.cosh r ↔
      Complex.normSq (x.z - p.z) + (x.t - p.t) ^ 2 < (Real.cosh r - 1) * (2 * x.t * p.t) := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  rw [h2]
  have h3 : (p.t * Real.sinh r) ^ 2 - (x.t - p.t * Real.cosh r) ^ 2 =
      (Real.cosh r - 1) * (2 * x.t * p.t) - (x.t - p.t) ^ 2 := by
    linear_combination (-p.t ^ 2) * Real.cosh_sq r
  constructor <;> intro h <;> linarith

/-- The coordinates of the points of a Euclidean ball that describes a hyperbolic ball. -/
theorem ball_subset_range_toEuclid (p : UpperHalfSpace) (r : ℝ) :
    ball (toEuclid (mk p.z (p.t * Real.cosh r) (mul_pos p.t_pos (Real.cosh_pos r))))
      (p.t * Real.sinh r) ⊆ Set.range toEuclid := by
  intro x hx
  have hp := p.t_pos
  have h1 : |x.snd - p.t * Real.cosh r| < p.t * Real.sinh r := by
    refine lt_of_le_of_lt ?_ (mem_ball.1 hx)
    rw [WithLp.prod_dist_eq_of_L2]
    refine Real.abs_le_sqrt ?_
    have h2 : dist x.snd (p.t * Real.cosh r) ^ 2 = (x.snd - p.t * Real.cosh r) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    have h3 : (toEuclid (mk p.z (p.t * Real.cosh r) (mul_pos p.t_pos (Real.cosh_pos r)))).snd =
      p.t * Real.cosh r := rfl
    rw [h3, h2]
    have := sq_nonneg (dist x.fst (toEuclid
      (mk p.z (p.t * Real.cosh r) (mul_pos p.t_pos (Real.cosh_pos r)))).fst)
    linarith
  have h2 : Real.sinh r < Real.cosh r := Real.sinh_lt_cosh r
  have h3 : 0 < x.snd := by
    have := (abs_lt.1 h1).1
    nlinarith
  exact ⟨mk x.fst x.snd h3, rfl⟩

/-- The intersection of two balls of hyperbolic space is connected or empty. -/
theorem isPreconnected_ball_inter_ball (p q : UpperHalfSpace) (r s : ℝ) :
    IsPreconnected (ball p r ∩ ball q s) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_inter]
    exact isPreconnected_empty
  rcases le_or_gt s 0 with hs | hs
  · rw [ball_eq_empty.2 hs, inter_empty]
    exact isPreconnected_empty
  rw [ball_eq_preimage_toEuclid p hr, ball_eq_preimage_toEuclid q hs, ← preimage_inter]
  refine IsPreconnected.preimage_of_isOpenMap ?_ toEuclid_injective isOpenMap_toEuclid
    (inter_subset_left.trans (ball_subset_range_toEuclid p r))
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- The balls of hyperbolic space are connected or empty. -/
theorem isPreconnected_ball (p : UpperHalfSpace) (r : ℝ) : IsPreconnected (ball p r) := by
  have := isPreconnected_ball_inter_ball p p r r
  rwa [inter_self] at this

/-- The balls of positive radius of hyperbolic space are contractible. -/
theorem contractibleSpace_ball (p : UpperHalfSpace) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace ↥(ball p r) := by
  have hρ : 0 < p.t * Real.sinh r := mul_pos p.t_pos (Real.sinh_pos_iff.2 hr)
  have : ContractibleSpace ↥(ball
      (toEuclid (mk p.z (p.t * Real.cosh r) (mul_pos p.t_pos (Real.cosh_pos r))))
      (p.t * Real.sinh r)) :=
    (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hρ⟩
  exact ((Homeomorph.setCongr (ball_eq_preimage_toEuclid p hr)).trans
    (isEmbedding_toEuclid.homeomorphOfSubsetRange
      (ball_subset_range_toEuclid p r))).contractibleSpace

/-- Two points of hyperbolic space are joined by a geodesic: a path of unit speed from the one to
the other whose length is their distance. -/
theorem exists_isometry_geodesic (p q : UpperHalfSpace) :
    ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧ γ 0 = p ∧ γ (dist p q) = q := by
  obtain ⟨g, ⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩ := exists_image_axis_mem_mem p q
  obtain ⟨α, rfl⟩ : ∃ α, axisPoint α = a := by
    have : a ∈ Set.range axisPoint := by rw [range_axisPoint]; exact ha
    exact this
  obtain ⟨β, rfl⟩ : ∃ β, axisPoint β = b := by
    have : b ∈ Set.range axisPoint := by rw [range_axisPoint]; exact hb
    exact this
  simp only at hga hgb
  have hd : dist p q = |β - α| := by
    rw [← hga, ← hgb, dist_smul, dist_axisPoint, abs_sub_comm]
  rcases le_total α β with h | h
  · refine ⟨fun s => g • axisPoint (α + s), Isometry.of_dist_eq fun s s' => ?_, ?_, ?_⟩
    · rw [dist_smul, dist_axisPoint, Real.dist_eq, add_sub_add_left_eq_sub]
    · show g • axisPoint (α + 0) = p
      rw [add_zero, hga]
    · show g • axisPoint (α + dist p q) = q
      rw [hd, abs_of_nonneg (sub_nonneg.2 h), add_sub_cancel, hgb]
  · refine ⟨fun s => g • axisPoint (α - s), Isometry.of_dist_eq fun s s' => ?_, ?_, ?_⟩
    · rw [dist_smul, dist_axisPoint, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    · show g • axisPoint (α - 0) = p
      rw [sub_zero, hga]
    · show g • axisPoint (α - dist p q) = q
      rw [hd, abs_of_nonpos (sub_nonpos.2 h), neg_sub, sub_sub_cancel, hgb]

end UpperHalfSpace

end Hyperbolic
