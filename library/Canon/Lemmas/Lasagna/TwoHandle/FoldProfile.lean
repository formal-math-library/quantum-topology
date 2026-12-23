/-
The profile of the model of a fold of a surface over a cocore.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The profile of a fold

Near a fold a surface is, in suitable coordinates, the paraboloid `x₃ = 0`,
`x₁² + x₂² = (13/5 - x₀)/5`.  Stretching the last three coordinates by a positive function of `x₀`
turns it into a surface of revolution of radius `stretch x₀ * √((13/5 - x₀)/5)`, which is thin
for small `|x₀|` and straight on the two bands `29/50 ≤ |x₀| ≤ 43/50`, where it lies on the rays
from the centres `(±1/2, 0, 0, 0)` of a split diagram.  From `|x₀| = 87/100` on the factor is the
constant `13/10`: then the radius lies above the rays, so the tip is star-shaped about points of
the axis beyond the band.

## Main definitions

* `Lasagna.FoldProfile.radius`: the wanted radius near the neck.
* `Lasagna.FoldProfile.stretch`: the factor of the stretch.
* `Lasagna.FoldProfile.radiusSq`: the square of the radius of the stretched surface.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Lasagna

namespace FoldProfile

/-- The bump that is `1` at the waist. -/
def waistBump : ContDiffBump (0 : ℝ) := ⟨27 / 50, 29 / 50, by norm_num, by norm_num⟩

/-- The weight of the wanted radius: `1` up to `|x| = 43/50`, `0` from `|x| = 87/100` on, and
decreasing in `|x|`. -/
def neckWeight (x : ℝ) : ℝ := Real.smoothTransition (87 - 100 * |x|)

/-- The radius wanted near the neck: `1/10` at the waist, `2|x| - 1` from `|x| = 29/50` on. -/
def radius (x : ℝ) : ℝ := (1 - waistBump x) * (2 * |x| - 1) + waistBump x * (1 / 10)

theorem waistBump_of_le {x : ℝ} (h : |x| ≤ 27 / 50) : waistBump x = 1 :=
  waistBump.one_of_mem_closedBall (by simpa [waistBump, Real.dist_eq] using h)

theorem waistBump_of_ge {x : ℝ} (h : 29 / 50 ≤ |x|) : waistBump x = 0 :=
  waistBump.zero_of_le_dist (by simpa [waistBump, Real.dist_eq] using h)

theorem neckWeight_of_le {x : ℝ} (h : |x| ≤ 43 / 50) : neckWeight x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem neckWeight_of_ge {x : ℝ} (h : 87 / 100 ≤ |x|) : neckWeight x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem neckWeight_mem (x : ℝ) : 0 ≤ neckWeight x ∧ neckWeight x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight decreases in `|x|`. -/
theorem neckWeight_anti {x y : ℝ} (h : |x| ≤ |y|) : neckWeight y ≤ neckWeight x :=
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_neckWeight : ContDiff ℝ ∞ neckWeight := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 43 / 50 by norm_num)] with y hy
    exact neckWeight_of_le (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hy).le)
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hx)))

theorem radius_waist {x : ℝ} (h : |x| ≤ 27 / 50) : radius x = 1 / 10 := by
  rw [radius, waistBump_of_le h]; ring

theorem radius_straight {x : ℝ} (h : 29 / 50 ≤ |x|) : radius x = 2 * |x| - 1 := by
  rw [radius, waistBump_of_ge h]; ring

theorem radius_pos (x : ℝ) : 0 < radius x := by
  have h0 : 0 ≤ waistBump x := waistBump.nonneg
  have h1 : waistBump x ≤ 1 := waistBump.le_one
  rcases le_or_gt |x| (27 / 50) with h | h
  · rw [radius_waist h]; norm_num
  · have h2 : (2 : ℝ) / 25 ≤ 2 * |x| - 1 := by linarith
    unfold radius
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)]

/-- At most `1/5` up to `|x| = 3/5`. -/
theorem radius_le {x : ℝ} (h : |x| ≤ 3 / 5) : radius x ≤ 1 / 5 := by
  have h0 : 0 ≤ waistBump x := waistBump.nonneg
  have h1 : waistBump x ≤ 1 := waistBump.le_one
  have h2 : 2 * |x| - 1 ≤ 1 / 5 := by linarith
  unfold radius
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)]

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (1 : ℝ) / 10)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 27 / 50 by norm_num)] with y hy
    exact radius_waist (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hy).le)
  · have hb : ContDiffAt ℝ ∞ (fun y => waistBump y) x := waistBump.contDiffAt
    exact ((contDiffAt_const.sub hb).mul
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const)).add
      (hb.mul contDiffAt_const)

/-- The radius of the paraboloid. -/
def paraboloidRadius (x : ℝ) : ℝ := √((13 / 5 - x) / 5)

theorem paraboloidRadius_pos {x : ℝ} (h : x < 13 / 5) : 0 < paraboloidRadius x :=
  Real.sqrt_pos.2 (by linarith)

/-- The factor of the stretch: it carries the paraboloid's radius to `radius` near the neck and
is `13/10` from `|x| = 87/100` on. -/
def stretch (x : ℝ) : ℝ := 13 / 10 + neckWeight x * (radius x / paraboloidRadius x - 13 / 10)

theorem stretch_of_ge {x : ℝ} (h : 87 / 100 ≤ |x|) : stretch x = 13 / 10 := by
  rw [stretch, neckWeight_of_ge h]; ring

theorem stretch_mul_paraboloidRadius {x : ℝ} (h : |x| ≤ 43 / 50) :
    stretch x * paraboloidRadius x = radius x := by
  have hx : x < 13 / 5 := by linarith [le_abs_self x]
  have := (paraboloidRadius_pos hx).ne'
  rw [stretch, neckWeight_of_le h]
  field_simp
  ring

theorem stretch_pos (x : ℝ) : 0 < stretch x := by
  rcases le_or_gt (87 / 100) |x| with h | h
  · rw [stretch_of_ge h]; norm_num
  · have hx : x < 13 / 5 := by linarith [le_abs_self x]
    have hq : 0 < radius x / paraboloidRadius x := div_pos (radius_pos x) (paraboloidRadius_pos hx)
    obtain ⟨h0, h1⟩ := neckWeight_mem x
    unfold stretch
    rcases h1.eq_or_lt with e | l
    · rw [e]; linarith
    · nlinarith

theorem contDiff_stretch : ContDiff ℝ ∞ stretch := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases le_or_gt x 1 with h | h
  · have hp : ContDiffAt ℝ ∞ paraboloidRadius x :=
      ((contDiffAt_const.sub contDiffAt_id).div_const 5).sqrt (by simp; linarith)
    have hne : paraboloidRadius x ≠ 0 := (paraboloidRadius_pos (by linarith)).ne'
    exact contDiffAt_const.add (contDiff_neckWeight.contDiffAt.mul
      ((contDiff_radius.contDiffAt.div hp hne).sub contDiffAt_const))
  · refine (contDiffAt_const (c := (13 : ℝ) / 10)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact stretch_of_ge (by linarith [le_abs_self y, mem_Ioi.1 hy])

/-- The square of the radius of the stretched paraboloid. -/
def radiusSq (x : ℝ) : ℝ := stretch x ^ 2 * ((13 / 5 - x) / 5)

theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq :=
  (contDiff_stretch.pow 2).mul ((contDiff_const.sub contDiff_id).div_const 5)

theorem radiusSq_pos {x : ℝ} (h : x < 13 / 5) : 0 < radiusSq x :=
  mul_pos (pow_pos (stretch_pos x) 2) (by linarith)

theorem radiusSq_eq_zero_iff {x : ℝ} : radiusSq x = 0 ↔ x = 13 / 5 := by
  simp only [radiusSq, mul_eq_zero, pow_eq_zero_iff two_ne_zero, (stretch_pos x).ne', false_or,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, sub_eq_zero]
  exact eq_comm

theorem le_of_radiusSq_nonneg {x : ℝ} (h : 0 ≤ radiusSq x) : x ≤ 13 / 5 := by
  by_contra hx
  have : radiusSq x < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (stretch_pos x) 2) (by linarith [not_le.1 hx])
  linarith

theorem radiusSq_of_ge {x : ℝ} (h : 87 / 100 ≤ |x|) :
    radiusSq x = 169 / 500 * (13 / 5 - x) := by
  rw [radiusSq, stretch_of_ge h]; ring

theorem radiusSq_of_le {x : ℝ} (h : |x| ≤ 43 / 50) : radiusSq x = radius x ^ 2 := by
  have hx : x < 13 / 5 := by linarith [le_abs_self x]
  rw [radiusSq, ← stretch_mul_paraboloidRadius h, mul_pow, paraboloidRadius,
    Real.sq_sqrt (by linarith)]

/-- On the two bands the surface is straight. -/
theorem radiusSq_straight {x : ℝ} (h₁ : 29 / 50 ≤ |x|) (h₂ : |x| ≤ 43 / 50) :
    radiusSq x = (2 * |x| - 1) ^ 2 := by
  rw [radiusSq_of_le h₂, radius_straight h₁]

theorem radiusSq_waist {x : ℝ} (h : |x| ≤ 3 / 5) : radiusSq x ≤ 1 / 25 := by
  have := radius_le h
  have := radius_pos x
  rw [radiusSq_of_le (h.trans (by norm_num))]
  nlinarith

/-- The radius at a point, between that of the paraboloid times `13/10` and the wanted one. -/
theorem stretch_mul_paraboloidRadius_eq {x : ℝ} (hx : x < 13 / 5) :
    stretch x * paraboloidRadius x =
      (1 - neckWeight x) * (13 / 10 * paraboloidRadius x) + neckWeight x * radius x := by
  have := (paraboloidRadius_pos hx).ne'
  unfold stretch
  field_simp
  ring

/-- Where the weight moves, the wanted radius lies below that of the paraboloid times `13/10`. -/
theorem radius_le_paraboloidRadius {x : ℝ} (h₁ : 29 / 50 ≤ |x|) (h₂ : |x| ≤ 87 / 100) :
    radius x ≤ 13 / 10 * paraboloidRadius x := by
  have hx : x ≤ 87 / 100 := (le_abs_self x).trans h₂
  have hs : paraboloidRadius x ^ 2 = (13 / 5 - x) / 5 := Real.sq_sqrt (by linarith)
  have hp := paraboloidRadius_pos (x := x) (by linarith)
  rw [radius_straight h₁]
  nlinarith

/-- Between the straight bands and the constant stretch the surface stays wide. -/
theorem radiusSq_transition {x : ℝ} (h₁ : 43 / 50 ≤ |x|) (h₂ : |x| ≤ 87 / 100) :
    324 / 625 ≤ radiusSq x := by
  have hx : x < 13 / 5 := by linarith [le_abs_self x]
  have hs : paraboloidRadius x ^ 2 = (13 / 5 - x) / 5 := Real.sq_sqrt (by linarith)
  have hle := radius_le_paraboloidRadius (x := x) (by linarith) h₂
  have hr : radius x = 2 * |x| - 1 := radius_straight (by linarith)
  obtain ⟨h0, hb⟩ := neckWeight_mem x
  have hlow : 18 / 25 ≤ stretch x * paraboloidRadius x := by
    rw [stretch_mul_paraboloidRadius_eq hx]
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hb)]
  calc (324 : ℝ) / 625 = (18 / 25) ^ 2 := by norm_num
    _ ≤ (stretch x * paraboloidRadius x) ^ 2 := pow_le_pow_left₀ (by norm_num) hlow 2
    _ = radiusSq x := by rw [mul_pow, hs, radiusSq]

/-- The unit sphere meets the surface only in the circles at `x = ±4/5`. -/
theorem sq_add_radiusSq_eq_one_iff {x : ℝ} :
    x ^ 2 + radiusSq x = 1 ↔ |x| = 4 / 5 := by
  have hxx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hnn := abs_nonneg x
  constructor
  · intro e
    rcases le_or_gt |x| (3 / 5) with h | h
    · nlinarith [radiusSq_waist h]
    rcases le_or_gt |x| (43 / 50) with h' | h'
    · rw [radiusSq_straight (by linarith) h', hxx] at e
      have : (5 * |x| - 4) * |x| = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h'' | h'' <;> linarith
    rcases le_or_gt |x| (87 / 100) with h'' | h''
    · nlinarith [radiusSq_transition h'.le h'']
    · rw [radiusSq_of_ge h''.le] at e
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h''
        nlinarith
      · rw [abs_of_neg hx] at h''
        nlinarith
  · intro h
    rw [radiusSq_straight (by linarith) (by linarith), hxx, h]
    norm_num

/-- The surface lies in the unit ball exactly for `|x| ≤ 4/5`. -/
theorem sq_add_radiusSq_le_one_iff {x : ℝ} :
    x ^ 2 + radiusSq x ≤ 1 ↔ |x| ≤ 4 / 5 := by
  have hxx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hnn := abs_nonneg x
  constructor
  · intro e
    by_contra h
    rw [not_le] at h
    rcases le_or_gt |x| (43 / 50) with h' | h'
    · rw [radiusSq_straight (by linarith) h', hxx] at e
      nlinarith
    rcases le_or_gt |x| (87 / 100) with h'' | h''
    · nlinarith [radiusSq_transition h'.le h'']
    · rw [radiusSq_of_ge h''.le] at e
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h''
        nlinarith
      · rw [abs_of_neg hx] at h''
        nlinarith
  · intro h
    rcases le_or_gt |x| (3 / 5) with h' | h'
    · nlinarith [radiusSq_waist h']
    · rw [radiusSq_straight (by linarith) (by linarith), hxx]
      nlinarith

end FoldProfile

end Lasagna

end
