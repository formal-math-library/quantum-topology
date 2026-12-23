/-
The ball of the neck at the inner wall of the torus of the standard handle.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Torus
import Canon.Lemmas.Lasagna.Twist.Handle.BallOfInverse
import Canon.Lemmas.Lasagna.Twist.Neck.Models
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The neck of the inner wall

The coordinate along the neck goes to a height close to `± 1` already near `± 3/10`, the distance
from the neck's axis is rescaled so that the circle of radius `3/5` goes to the inner wall of the
torus at that height and the closed ball stays inside the solid torus.  After the inversion this
is a ball of the open unit ball which meets the standard handle in the tube of the neck.

## Main definitions and results

* `Lasagna.StandardHandle.height`: the height of a coordinate.
* `Lasagna.StandardHandle.squash`: the rescaled distance.
* `Lasagna.StandardHandle.neckMap`: the map to the torus space.
* `Lasagna.StandardHandle.neckMap_mem_torusSet_iff`: it meets the torus in the tube.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna.StandardHandle

open Lasagna.TubeNeck (tubeSet)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The largest height of the neck. -/
def maxHeight : ℝ := 49999 / 50000

/-- The height of the coordinate `x` along the neck. -/
def height (x : ℝ) : ℝ := maxHeight * x / √(x ^ 2 + 1 / 1000000)

/-- The coordinate at the height `z`. -/
def heightInv (z : ℝ) : ℝ := z / (1000 * √(maxHeight ^ 2 - z ^ 2))

theorem abs_height_lt (x : ℝ) : |height x| < maxHeight := by
  have hs : 0 < √(x ^ 2 + 1 / 1000000) := Real.sqrt_pos.2 (by positivity)
  have hx : |x| < √(x ^ 2 + 1 / 1000000) := by
    rw [Real.lt_sqrt (abs_nonneg x), sq_abs]
    norm_num
  rw [height, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (show (0 : ℝ) < maxHeight by
    norm_num [maxHeight]), div_lt_iff₀ hs]
  exact mul_lt_mul_of_pos_left hx (by norm_num [maxHeight])

theorem abs_height_lt_one (x : ℝ) : |height x| < 1 :=
  (abs_height_lt x).trans (by norm_num [maxHeight])

theorem contDiff_height : ContDiff ℝ ∞ height :=
  (contDiff_const.mul contDiff_id).div
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne'

theorem height_neg (x : ℝ) : height (-x) = -height x := by
  simp [height, neg_div]

theorem heightInv_height (x : ℝ) : heightInv (height x) = x := by
  have hc : (0 : ℝ) < maxHeight := by norm_num [maxHeight]
  have hs : 0 < √(x ^ 2 + 1 / 1000000) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(x ^ 2 + 1 / 1000000) ^ 2 = x ^ 2 + 1 / 1000000 := Real.sq_sqrt (by positivity)
  have key : maxHeight ^ 2 - height x ^ 2 =
      (maxHeight / (1000 * √(x ^ 2 + 1 / 1000000))) ^ 2 := by
    rw [height, div_pow, div_pow, mul_pow, mul_pow, hs2]
    field_simp
    ring
  rw [heightInv, key, Real.sqrt_sq (by positivity), height]
  field_simp

theorem contDiffAt_heightInv {z : ℝ} (hz : |z| < maxHeight) : ContDiffAt ℝ ∞ heightInv z := by
  have h : 0 < maxHeight ^ 2 - z ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
  exact contDiffAt_id.div (contDiffAt_const.mul
    (((contDiffAt_const.sub (contDiffAt_id.pow 2))).sqrt h.ne'))
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 h).ne')

theorem strictMono_height : StrictMono height := by
  refine (contDiff_height.continuous.strictMono_of_inj fun a b h => ?_).resolve_right fun h => ?_
  · rw [← heightInv_height a, h, heightInv_height]
  · have h1 := h one_pos
    have h0 : height 0 = 0 := by simp [height]
    have : 0 < height 1 := by
      unfold height
      refine div_pos (by norm_num [maxHeight]) (Real.sqrt_pos.2 (by norm_num))
    linarith

/-- The square of the inner radius of the torus at the height `z`. -/
def innerSq (z : ℝ) : ℝ := 4 - halfWidth z

theorem innerSq_bounds {z : ℝ} (h : |z| ≤ 1) : 12 / 5 ≤ innerSq z ∧ innerSq z ≤ 3 := by
  constructor <;> unfold innerSq <;> linarith [one_le_halfWidth h, halfWidth_le h]

theorem contDiffAt_halfWidth {z : ℝ} (h : |z| < 1) : ContDiffAt ℝ ∞ halfWidth z := by
  have hz : 0 < 1 - z ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one z).2 h]
  have hL := (log_pos_of_abs_lt_one h).2
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log (2 / (1 - t ^ 2))) z :=
    (contDiffAt_const.div (contDiffAt_const.sub
      ((show ContDiffAt ℝ ∞ (fun t : ℝ => t) z from contDiffAt_id).pow 2)) hz.ne').log
      (div_pos two_pos hz).ne'
  exact (contDiffAt_const.add (contDiffAt_const.div h1 hL.ne')).sqrt
    (by positivity : (1 : ℝ) + 1 / Real.log (2 / (1 - z ^ 2)) ≠ 0)

theorem contDiffAt_innerSq {z : ℝ} (h : |z| < 1) : ContDiffAt ℝ ∞ innerSq z :=
  contDiffAt_const.sub (contDiffAt_halfWidth h)

/-- The rescaling of the vector `(a, b)`: the unit circle comes from the radius `3/5`. -/
def squash (a b : ℝ) : ℝ := 4 / √(1 + 119 / 9 * (a ^ 2 + b ^ 2))

theorem squash_sq (a b : ℝ) :
    squash a b ^ 2 * (a ^ 2 + b ^ 2) = 16 * (a ^ 2 + b ^ 2) / (1 + 119 / 9 * (a ^ 2 + b ^ 2)) := by
  rw [squash, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The map of the neck to the space of the torus. -/
def neckMap (x : E4) : E4 :=
  !₂[√(innerSq (height (x 0))) * squash (x 1) (x 2) * x 1,
    √(innerSq (height (x 0))) * squash (x 1) (x 2) * x 2, height (x 0), x 3]

theorem neckMap_apply (x : E4) :
    radial (neckMap x) = innerSq (height (x 0)) * (squash (x 1) (x 2) ^ 2 * (x 1 ^ 2 + x 2 ^ 2)) ∧
      neckMap x 2 = height (x 0) ∧ neckMap x 3 = x 3 := by
  have h := (innerSq_bounds (abs_height_lt_one (x 0)).le).1
  refine ⟨?_, by simp [neckMap], by simp [neckMap]⟩
  simp only [radial, neckMap]
  simp [mul_pow, Real.sq_sqrt (show 0 ≤ innerSq (height (x 0)) by linarith)]
  ring

theorem radial_neckMap_le {x : E4} (hx : x 1 ^ 2 + x 2 ^ 2 ≤ 1) :
    radial (neckMap x) ≤ 27 / 8 := by
  obtain ⟨h1, h2⟩ := innerSq_bounds (abs_height_lt_one (x 0)).le
  rw [(neckMap_apply x).1, squash_sq]
  have h0 : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
  have : 16 * (x 1 ^ 2 + x 2 ^ 2) / (1 + 119 / 9 * (x 1 ^ 2 + x 2 ^ 2)) ≤ 9 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc innerSq (height (x 0)) * _ ≤ 3 * (9 / 8) :=
        mul_le_mul h2 this (by positivity) (by norm_num)
    _ = _ := by norm_num

theorem coord_sq_le_norm_sq (x : E4) : x 1 ^ 2 + x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 3)]

/-- The closed ball stays away from the spot. -/
theorem lt_norm_neckMap_sub_spot {x : E4} (hx : ‖x‖ ≤ 1) :
    1 / 10 < ‖neckMap x - spot‖ := by
  have h := radial_neckMap_le (x := x)
    ((coord_sq_le_norm_sq x).trans (by nlinarith [norm_nonneg x]))
  have h0 : |neckMap x 0| ≤ 37 / 20 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    unfold radial at h
    nlinarith [sq_nonneg (neckMap x 1)]
  have h1 : |(neckMap x - spot) 0| ≤ ‖neckMap x - spot‖ :=
    PiLp.norm_apply_le (neckMap x - spot) 0
  rw [PiLp.sub_apply, spot_apply.1] at h1
  linarith [neg_abs_le (neckMap x 0 - 2), (abs_le.1 h0).2]

/-- **The neck meets the torus in the tube.** -/
theorem neckMap_mem_torusSet_iff {x : E4} (hx : ‖x‖ ≤ 1) :
    neckMap x ∈ torusSet ↔ x ∈ tubeSet := by
  obtain ⟨e, e2, e3⟩ := neckMap_apply x
  obtain ⟨hi, -⟩ := innerSq_bounds (abs_height_lt_one (x 0)).le
  have hr := radial_neckMap_le (x := x)
    ((coord_sq_le_norm_sq x).trans (by nlinarith [norm_nonneg x]))
  have hw := one_le_halfWidth (abs_height_lt_one (x 0)).le
  have hne : |height (x 0)| ≠ 1 := (abs_height_lt_one (x 0)).ne
  rw [mem_torusSet_iff, e2, e3]
  simp only [(abs_height_lt_one (x 0)).le, hne, false_and, or_false, true_and]
  have key : |radial (neckMap x) - 4| = halfWidth (height (x 0)) ↔
      x 1 ^ 2 + x 2 ^ 2 = 9 / 25 := by
    rw [abs_of_nonpos (by linarith), neg_sub, e, squash_sq,
      show halfWidth (height (x 0)) = 4 - innerSq (height (x 0)) by unfold innerSq; ring,
      sub_right_inj, mul_eq_left₀ (by linarith : innerSq (height (x 0)) ≠ 0),
      div_eq_one_iff_eq (by positivity)]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · rintro ⟨h3, h⟩
    have hn : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
    simp only [Real.norm_eq_abs, sq_abs, h3] at hn
    have habs : |x 0| ≤ 4 / 5 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    exact ⟨⟨h3, h.trans (TubeNeck.profile_of_abs_le (by norm_num) habs).symm⟩, habs⟩
  · rintro ⟨⟨h3, h⟩, habs⟩
    exact ⟨h3, h.trans (TubeNeck.profile_of_abs_le (by norm_num) habs)⟩

/-- A left inverse of the map of the neck. -/
def neckInv (y : E4) : E4 :=
  !₂[heightInv (y 2),
    (y 0 / √(innerSq (y 2))) / √(16 - 119 / 9 * (radial y / innerSq (y 2))),
    (y 1 / √(innerSq (y 2))) / √(16 - 119 / 9 * (radial y / innerSq (y 2))), y 3]

/-- The domain of the left inverse. -/
def neckRegion : Set E4 :=
  {y | |y 2| < maxHeight ∧ 119 / 9 * radial y < 16 * innerSq (y 2) ∧ y ≠ spot}

theorem isOpen_neckRegion : IsOpen neckRegion := by
  have h1 : IsOpen {y : E4 | |y 2| < maxHeight} :=
    isOpen_lt (contDiff_coord 2).continuous.abs continuous_const
  have hc : ContinuousOn (fun y : E4 => 16 * innerSq (y 2) - 119 / 9 * radial y)
      {y : E4 | |y 2| < maxHeight} :=
    fun y hy => by
      have hR : ContinuousAt (fun y : E4 => innerSq (y 2)) y :=
        ContinuousAt.comp (f := fun y : E4 => y 2)
          (contDiffAt_innerSq (lt_trans (show |y 2| < maxHeight from hy)
            (by norm_num [maxHeight]))).continuousAt (contDiff_coord 2).continuous.continuousAt
      exact ((hR.const_mul 16).sub
        (contDiff_radial.continuous.continuousAt.const_mul (119 / 9))).continuousWithinAt
  have := ((hc.isOpen_inter_preimage h1 isOpen_Ioi (t := Ioi (0 : ℝ))).inter
    (isOpen_ne (x := spot)))
  convert this using 1
  ext y
  simp [neckRegion, and_assoc]

theorem mapsTo_neckMap :
    MapsTo neckMap {x | neckMap x ≠ spot} neckRegion := fun x hx => by
  obtain ⟨e, e2, -⟩ := neckMap_apply x
  obtain ⟨hi, -⟩ := innerSq_bounds (abs_height_lt_one (x 0)).le
  refine ⟨e2 ▸ abs_height_lt (x 0), ?_, hx⟩
  rw [e, e2, squash_sq, ← mul_assoc, mul_comm (119 / 9 : ℝ), mul_comm 16 (innerSq _), mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem neckInv_neckMap (x : E4) : neckInv (neckMap x) = x := by
  obtain ⟨e, e2, e3⟩ := neckMap_apply x
  obtain ⟨hi, -⟩ := innerSq_bounds (abs_height_lt_one (x 0)).le
  have hr : 0 < √(innerSq (height (x 0))) := Real.sqrt_pos.2 (by linarith)
  set P := 1 + 119 / 9 * (x 1 ^ 2 + x 2 ^ 2) with hP
  have hP0 : 0 < P := by positivity
  have hsP := Real.sqrt_pos.2 hP0
  have key : √(16 - 119 / 9 * (radial (neckMap x) / innerSq (neckMap x 2))) = 4 / √P := by
    rw [e, e2, mul_div_cancel_left₀ _ (by linarith : innerSq (height (x 0)) ≠ 0), squash_sq,
      show 16 - 119 / 9 * (16 * (x 1 ^ 2 + x 2 ^ 2) / P) = 16 / P by
        rw [hP]; field_simp; ring,
      Real.sqrt_div' _ hP0.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : squash (x 1) (x 2) = 4 / √P := rfl
  have hcoord : ∀ t : ℝ, √(innerSq (height (x 0))) * squash (x 1) (x 2) * t /
      √(innerSq (height (x 0))) / (4 / √P) = t := fun t => by
    rw [hq]
    field_simp
  ext i
  fin_cases i
  · simp [neckInv, e2, heightInv_height]
  · show neckMap x 0 / √(innerSq (neckMap x 2)) /
      √(16 - 119 / 9 * (radial (neckMap x) / innerSq (neckMap x 2))) = x 1
    rw [key, e2]
    exact hcoord (x 1)
  · show neckMap x 1 / √(innerSq (neckMap x 2)) /
      √(16 - 119 / 9 * (radial (neckMap x) / innerSq (neckMap x 2))) = x 2
    rw [key, e2]
    exact hcoord (x 2)
  · simp [neckInv, e3]

theorem contDiffOn_neckInv : ContDiffOn ℝ ∞ neckInv neckRegion := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have hz : |y 2| < 1 := lt_trans hy.1 (by norm_num [maxHeight])
  obtain ⟨hi, -⟩ := innerSq_bounds hz.le
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y i) y := fun i =>
    (contDiff_coord i).contDiffAt
  have hR : ContDiffAt ℝ ∞ (fun y : E4 => innerSq (y 2)) y :=
    (contDiffAt_innerSq hz).comp (f := fun y : E4 => y 2) y (hc 2)
  have hpos : 0 < 16 - 119 / 9 * (radial y / innerSq (y 2)) := by
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    exact hy.2.1
  have hs : ContDiffAt ℝ ∞ (fun y : E4 => √(16 - 119 / 9 * (radial y / innerSq (y 2)))) y :=
    (contDiffAt_const.sub (contDiffAt_const.mul
      (contDiff_radial.contDiffAt.div hR (by linarith)))).sqrt hpos.ne'
  have hq : ContDiffAt ℝ ∞ (fun y : E4 => √(innerSq (y 2))) y := hR.sqrt (by linarith)
  have hcoord : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun z : E4 => neckInv z i) y := by
    intro i
    fin_cases i
    · have h : ContDiffAt ℝ ∞ (fun y : E4 => heightInv (y 2)) y :=
        (contDiffAt_heightInv hy.1).comp (f := fun y : E4 => y 2) y (hc 2)
      simpa [neckInv] using h
    · exact ((hc 0).div hq (Real.sqrt_pos.2 (by linarith)).ne').div hs (Real.sqrt_pos.2 hpos).ne'
    · exact ((hc 1).div hq (Real.sqrt_pos.2 (by linarith)).ne').div hs (Real.sqrt_pos.2 hpos).ne'
    · simpa [neckInv] using hc 3
  exact contDiffAt_euclidean.2 hcoord

theorem contDiff_neckMap : ContDiff ℝ ∞ neckMap := by
  refine contDiff_euclidean.2 fun i => ?_
  have hR : ContDiff ℝ ∞ fun x : E4 => √(innerSq (height (x 0))) :=
    contDiff_iff_contDiffAt.2 fun x =>
      ((contDiffAt_innerSq (abs_height_lt_one (x 0))).comp (f := fun x : E4 => height (x 0)) x
        (contDiff_height.comp (contDiff_coord 0)).contDiffAt).sqrt
        (by simp only [Function.comp_apply]
            linarith [(innerSq_bounds (abs_height_lt_one (x 0)).le).1])
  have hq : ContDiff ℝ ∞ fun x : E4 => squash (x 1) (x 2) :=
    contDiff_const.div ((contDiff_const.add (contDiff_const.mul
      (((contDiff_coord 1).pow 2).add ((contDiff_coord 2).pow 2)))).sqrt
        fun x => by positivity) fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  fin_cases i
  · simpa [neckMap] using (hR.mul hq).mul (contDiff_coord 1)
  · simpa [neckMap] using (hR.mul hq).mul (contDiff_coord 2)
  · exact contDiff_height.comp (contDiff_coord 0)
  · simpa [neckMap] using contDiff_coord 3

/-- **The ball of the neck**, with a reflection in `x₃` if needed. -/
theorem exists_neckBall :
    ∃ (S : E4 →L[ℝ] E4) (b : Ball (Manifold.Orientation.euclidean 4)),
      (S = ContinuousLinearMap.id ℝ E4 ∨ S = flipCoord 3) ∧
        (∀ x, b.toFun x = invert (neckMap (S x))) ∧ b.image ⊆ Metric.ball 0 1 := by
  have hU : IsOpen {x : E4 | neckMap x ≠ spot} :=
    isOpen_compl_singleton.preimage contDiff_neckMap.continuous
  have hcU : closedBall (0 : E4) 1 ⊆ {x | neckMap x ≠ spot} := fun x hx e => by
    have := lt_norm_neckMap_sub_spot (mem_closedBall_zero_iff.1 hx)
    rw [e, sub_self, norm_zero] at this
    norm_num at this
  have hopen : IsOpen ({z : E4 | z ≠ 0} ∩ uninvert ⁻¹' neckRegion) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (contDiffAt_uninvert hz).continuousAt.continuousWithinAt)
      isOpen_compl_singleton isOpen_neckRegion
  obtain ⟨S, b, hS, hb⟩ := exists_ball_of_leftInverse 3 hU hcU
    (φ := invert ∘ neckMap) (g := neckInv ∘ uninvert)
    (fun x hx => ((contDiffAt_invert hx).comp x
      contDiff_neckMap.contDiffAt).contDiffWithinAt)
    hopen (fun x hx => ⟨invert_ne_zero hx, by
      show uninvert (invert (neckMap x)) ∈ neckRegion
      rw [uninvert_invert hx]
      exact mapsTo_neckMap hx⟩)
    (fun z hz => ((contDiffOn_neckInv.contDiffAt (isOpen_neckRegion.mem_nhds hz.2)).comp z
      (contDiffAt_uninvert hz.1)).contDiffWithinAt)
    (fun x hx => by simp only [Function.comp_apply, uninvert_invert hx, neckInv_neckMap])
  refine ⟨S, b, hS, hb, ?_⟩
  simp only [Function.comp_apply] at hb
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  have hSx : ‖S x‖ ≤ 1 := by
    rcases hS with rfl | rfl
    · exact hx
    · rwa [norm_flipCoord]
  have h := lt_norm_neckMap_sub_spot hSx
  rw [hb, mem_ball_zero_iff, norm_invert]
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- The ball of the neck meets the handle in the tube. -/
theorem invert_neckMap_mem_carrier_iff {x : E4} (hx : ‖x‖ ≤ 1) :
    invert (neckMap x) ∈ carrier ↔ x ∈ tubeSet := by
  have h := lt_norm_neckMap_sub_spot hx
  have hne : neckMap x ≠ spot := ne_spot_of_far h.le
  rw [mem_carrier_iff, uninvert_invert hne, ← neckMap_mem_torusSet_iff hx, norm_invert]
  exact ⟨fun h' => h'.2.2, fun h' =>
    ⟨invert_ne_zero hne, inv_le_one_of_one_le₀ (by linarith), h'⟩⟩

end Lasagna.StandardHandle

end
