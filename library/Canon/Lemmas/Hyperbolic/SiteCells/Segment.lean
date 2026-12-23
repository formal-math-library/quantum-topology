/-
Segments of hyperbolic space as central projections of segments of the future cone.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Mathlib.Topology.UnitInterval

/-!
# Segments of hyperbolic space

The projection to hyperbolic space of the linear segment between the vectors of two points joins
them continuously, commutes with orientation preserving isometries and stays in every horoball
that contains the two points.

## Main results

* `Hyperbolic.SiteCells.segmentPoint`
* `Hyperbolic.SiteCells.segmentPoint_mem_horoball`
-/

noncomputable section

open Set
open scoped MatrixGroups unitInterval

namespace Hyperbolic.SiteCells

/-- The linear segment between the vectors of two points. -/
def segmentVec (x y : UpperHalfSpace) (s : I) : Space :=
  (1 - (s : ℝ)) • ofPoint x + (s : ℝ) • ofPoint y

/-- The segment lies in the open cone. -/
theorem segmentVec_mem_future (x y : UpperHalfSpace) (s : I) : segmentVec x y s ∈ future := by
  rcases s.2.2.lt_or_eq with h | h
  · exact add_mem_future (smul_mem_future (sub_pos.2 h) (ofPoint_mem_future x))
      (smul_mem_causal s.2.1 (future_subset_causal (ofPoint_mem_future y)))
  · simpa [segmentVec, h] using ofPoint_mem_future y

/-- The segment stays outside the hyperboloid. -/
theorem one_le_quad_segmentVec (x y : UpperHalfSpace) (s : I) : 1 ≤ quad (segmentVec x y s) := by
  rw [segmentVec, quad_add, quad_smul, quad_smul, quad_ofPoint, quad_ofPoint]
  simp only [map_smul, LinearMap.smul_apply, polar_ofPoint]
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) s.2.1)
    (sub_nonneg.2 (Real.one_le_cosh (dist x y)))]

/-- The point of hyperbolic space on the ray of a point of the segment. -/
def segmentPoint (x y : UpperHalfSpace) (s : I) : UpperHalfSpace :=
  rayPoint (segmentVec x y s) (segmentVec_mem_future x y s)

/-- The point of a ray is determined by any of its vectors. -/
theorem rayPoint_eq_of_smul_eq {z : Space} (hz : z ∈ future) {p : UpperHalfSpace} {c : ℝ}
    (hc : 0 < c) (h : c • ofPoint p = z) : rayPoint z hz = p := by
  have hq : √(quad z) = c := by
    rw [← h, quad_smul, quad_ofPoint, mul_one, Real.sqrt_sq hc.le]
  refine ofPoint_injective (smul_right_injective Space hc.ne' ?_)
  show c • ofPoint (rayPoint z hz) = c • ofPoint p
  rw [h, ← hq, smul_ofPoint_rayPoint]

/-- The segment starts at its first point. -/
theorem segmentPoint_zero (x y : UpperHalfSpace) : segmentPoint x y 0 = x :=
  rayPoint_eq_of_smul_eq _ one_pos (by simp [segmentVec])

/-- The segment ends at its second point. -/
theorem segmentPoint_one (x y : UpperHalfSpace) : segmentPoint x y 1 = y :=
  rayPoint_eq_of_smul_eq _ one_pos (by simp [segmentVec])

/-- The segments depend continuously on their ends. -/
theorem continuous_segmentPoint {Y : Type*} [TopologicalSpace Y] {x y : Y → UpperHalfSpace}
    {s : Y → I} (hx : Continuous x) (hy : Continuous y) (hs : Continuous s) :
    Continuous fun q => segmentPoint (x q) (y q) (s q) := by
  refine continuous_rayPoint.comp (Continuous.subtype_mk ?_ fun q => segmentVec_mem_future _ _ _)
  exact ((continuous_const.sub (continuous_subtype_val.comp hs)).smul
    (continuous_ofPoint.comp hx)).add
      ((continuous_subtype_val.comp hs).smul (continuous_ofPoint.comp hy))

/-- Isometries carry segments to segments. -/
theorem segmentPoint_smul (g : SL(2, ℂ)) (x y : UpperHalfSpace) (s : I) :
    segmentPoint (g • x) (g • y) s = g • segmentPoint x y s := by
  refine rayPoint_eq_of_smul_eq _ (Real.sqrt_pos.2 (segmentVec_mem_future x y s).2) ?_
  rw [segmentPoint, ← congruence_ofPoint g, ← map_smul, smul_ofPoint_rayPoint]
  simp [segmentVec, congruence_ofPoint]

/-- **Horoballs are convex.** -/
theorem segmentPoint_mem_horoball {A : SL(2, ℂ)} {x y : UpperHalfSpace} (hx : x ∈ horoball A)
    (hy : y ∈ horoball A) (s : I) : segmentPoint x y s ∈ horoball A := by
  rw [← polar_horoballVector_lt_iff] at hx hy ⊢
  have hlin : polar (horoballVector A) (segmentVec x y s) < 1 := by
    rw [segmentVec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases s.2.2.lt_or_eq with h | h
    · nlinarith [mul_lt_mul_of_pos_left hx (sub_pos.2 h), mul_le_mul_of_nonneg_left hy.le s.2.1]
    · simpa [h] using hy
  have hq := Real.one_le_sqrt.2 (one_le_quad_segmentVec x y s)
  rw [← smul_ofPoint_rayPoint (segmentVec_mem_future x y s), map_smul, smul_eq_mul] at hlin
  have hp : 0 ≤ polar (horoballVector A) (ofPoint (segmentPoint x y s)) :=
    polar_nonneg (horoballVector_mem A).1 (future_subset_causal (ofPoint_mem_future _))
  exact (le_mul_of_one_le_left hp hq).trans_lt hlin

end Hyperbolic.SiteCells
