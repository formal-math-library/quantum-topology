/-
The edge of two twisted bands and the double points of its projection.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistMaps
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The edge of the twisted bands

The edge of the two bands, after `n` twists of the band over the negative first axis and one
negative twist of the other band, has three kinds of points: those of the first slab
(`x < 0`), those of the second (`|x - 2| ≤ 1/10` above the plane `z = 0`) and those the twist
leaves alone.  Its vertical projection identifies two points only inside a slab, where the twist
turns the band through an odd multiple of a right angle.

## Main results

* `Knot.TwistModel.twistedEdge_bottom`, `Knot.TwistModel.twistedEdge_side`,
  `Knot.TwistModel.twistedEdge_fixed`: the three formulas.
* `Knot.TwistModel.double_point`: the classification of the double points.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

variable {n : ℤ} {s t : ℝ}

/-- The edge of the bands with `n` twists of one band and one negative twist of the other. -/
def twistedEdge (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := twist n (-1) (edgeCurve t)

/-- The parameters of the first slab. -/
def InBottom (t : ℝ) : Prop := cos t ^ 2 < 1 / 100

/-- The parameters of the second slab. -/
def InSide (t : ℝ) : Prop :=
  |edgeRadius t * edgeCos t - 2| ≤ 1 / 10 ∧ 99 < 200 * cos t ^ 2

theorem edgeCurve_zero (t : ℝ) : edgeCurve t 0 = edgeRadius t * edgeCos t := rfl

theorem edgeCurve_one (t : ℝ) : edgeCurve t 1 = edgeRadius t * edgeSin t := rfl

theorem edgeCurve_two (t : ℝ) : edgeCurve t 2 = (200 * cos t ^ 2 - 99) / 101 := rfl

theorem edgeCos_neg_iff : edgeCos t < 0 ↔ InBottom t := by
  rw [edgeCos, InBottom, div_lt_iff₀ (pow_pos (width_pos t) 2), zero_mul]
  constructor <;> intro h <;> linarith

theorem edgeCurve_zero_neg_iff : edgeCurve t 0 < 0 ↔ InBottom t := by
  rw [edgeCurve_zero, ← edgeCos_neg_iff]
  have := one_le_edgeRadius t
  constructor <;> intro h <;> nlinarith

theorem mem_bottomRegion_edge (h : InBottom t) : edgeCurve t ∈ bottomRegion :=
  mem_bottomRegion_of_neg (edgeCurve_mem t) (edgeCurve_zero_neg_iff.2 h)

theorem mem_sideRegion_edge (h : InSide t) : edgeCurve t ∈ sideRegion :=
  mem_sideRegion_of_pos (edgeCurve_mem t) h.1 (by rw [edgeCurve_two]; linarith [h.2])

/-- The distance to the axis in the first slab. -/
def bottomCoord (n : ℤ) (t : ℝ) : ℝ :=
  2 + (edgeRadius t - 2) * cos (2 * π * n * smoothTransition (edgeSin t + 1 / 2)) -
    ((200 * cos t ^ 2 - 99) / 101 + 1) * sin (2 * π * n * smoothTransition (edgeSin t + 1 / 2))

/-- The height in the first slab. -/
def bottomHeight (n : ℤ) (t : ℝ) : ℝ :=
  -1 + (edgeRadius t - 2) * sin (2 * π * n * smoothTransition (edgeSin t + 1 / 2)) +
    ((200 * cos t ^ 2 - 99) / 101 + 1) * cos (2 * π * n * smoothTransition (edgeSin t + 1 / 2))

/-- The angle in the second slab. -/
def sideTurn (t : ℝ) : ℝ :=
  -(2 * π) * smoothTransition (5 * (edgeRadius t * edgeCos t) - 19 / 2)

/-- The distance of the edge above the upper semicircle. -/
def sideOffset (t : ℝ) : ℝ :=
  (200 * cos t ^ 2 - 99) / 101 - sideHeight (edgeRadius t * edgeCos t)

/-- The second coordinate in the second slab. -/
def sideCoord (t : ℝ) : ℝ :=
  edgeRadius t * edgeSin t * cos (sideTurn t) - sideOffset t * sin (sideTurn t)

/-- The height in the second slab. -/
def sideTop (t : ℝ) : ℝ :=
  sideHeight (edgeRadius t * edgeCos t) + edgeRadius t * edgeSin t * sin (sideTurn t) +
    sideOffset t * cos (sideTurn t)

theorem edgeCurve_div_radius (t : ℝ) : edgeCurve t 1 / radius (edgeCurve t) = edgeSin t := by
  rw [edgeCurve_one, radius_edgeCurve, mul_div_cancel_left₀]
  linarith [one_le_edgeRadius t]

theorem bottomRadius_edge (n : ℤ) (t : ℝ) :
    bottomRadius n (edgeCurve t) = bottomCoord n t := by
  rw [bottomRadius, bottomAngle, edgeCurve_div_radius, radius_edgeCurve, edgeCurve_two]
  rfl

theorem twistedEdge_bottom (h : InBottom t) :
    twistedEdge n t =
      !₂[bottomCoord n t * edgeCos t, bottomCoord n t * edgeSin t, bottomHeight n t] := by
  have hr : edgeRadius t ≠ 0 := by linarith [one_le_edgeRadius t]
  rw [twistedEdge, twist_of_bottom (mem_bottomRegion_edge h), bottomRot, bottomRadius_edge,
    bottomAngle, edgeCurve_div_radius, radius_edgeCurve, edgeCurve_zero, edgeCurve_one,
    edgeCurve_two, bottomHeight]
  congr 1
  ext i
  fin_cases i
  · show _ * _ * (_ / _) = _ * _
    field_simp
  · show _ * _ * (_ / _) = _ * _
    field_simp
  · rfl

theorem one_lt_bottomCoord (h : InBottom t) : 1 < bottomCoord n t := by
  rw [← bottomRadius_edge, ← radius_bottomRot (mem_bottomRegion_edge h)]
  exact one_lt_radius (bottomRot_mem (mem_bottomRegion_edge h) _)

theorem twistedEdge_side (h : InSide t) :
    twistedEdge n t = !₂[edgeRadius t * edgeCos t, sideCoord t, sideTop t] := by
  rw [twistedEdge, twist_of_side (mem_sideRegion_edge h), sideRot]
  have : sideAngle (-1 : ℤ) (edgeCurve t) = sideTurn t := by
    rw [sideAngle, sideTurn, edgeCurve_zero]; push_cast; ring
  rw [this, edgeCurve_zero, edgeCurve_one, edgeCurve_two]
  rfl

theorem mem_outerRegion_edge (hA : ¬InBottom t) (hB : ¬InSide t) :
    edgeCurve t ∈ outerRegion := by
  obtain ⟨h1, -, -, -, h2⟩ := torus_bounds (levelFun_edgeCurve t)
  refine ⟨?_, ?_⟩
  · rcases (not_lt.1 (fun h => hA (edgeCurve_zero_neg_iff.1 h))).eq_or_lt with h | h
    · refine Or.inr (Or.inr (lt_abs.2 ?_))
      rw [← h] at h2
      rcases le_total 0 (edgeCurve t 1) with h' | h'
      · left; nlinarith
      · right; nlinarith
    · exact Or.inl h
  · rcases le_or_gt |edgeCurve t 0 - 2| (1 / 10) with h | h
    · have hz : 200 * cos t ^ 2 ≤ 99 := not_lt.1 fun hz => hB ⟨h, hz⟩
      obtain ⟨hx1, hx2⟩ := abs_le.1 h
      have h6 : 19 / 20 ≤ sideHeight (edgeCurve t 0) := by
        refine le_sqrt_of_sq_le ?_
        nlinarith [sq_le_sq' hx1 hx2]
      refine Or.inr ?_
      have : edgeCurve t 2 ≤ 0 := by rw [edgeCurve_two]; linarith
      nlinarith [sq_nonneg (edgeCurve t 1)]
    · exact Or.inl h

theorem twistedEdge_fixed (hA : ¬InBottom t) (hB : ¬InSide t) :
    twistedEdge n t = edgeCurve t :=
  (twist_eventuallyEq_of_outer n (-1) (mem_outerRegion_edge hA hB)).eq_of_nhds

theorem twistedEdge_zero_neg_iff : twistedEdge n t 0 < 0 ↔ InBottom t := by
  by_cases hA : InBottom t
  · rw [twistedEdge_bottom hA]
    exact iff_of_true (mul_neg_of_pos_of_neg (by linarith [one_lt_bottomCoord (n := n) hA])
      (edgeCos_neg_iff.2 hA)) hA
  · have h : twistedEdge n t 0 = edgeCurve t 0 := by
      by_cases hB : InSide t
      · rw [twistedEdge_side hB]; rfl
      · rw [twistedEdge_fixed hA hB]
    rw [h]
    exact edgeCurve_zero_neg_iff

/-- The first coordinate of the edge as a function of the sine of the parameter. -/
def sideX (S : ℝ) : ℝ :=
  (2 - 20 / 101 * (S * √(101 - 100 * S ^ 2))) * (1 - 2 / (101 - 100 * S ^ 2))

theorem edge_zero_eq_sideX (t : ℝ) : edgeRadius t * edgeCos t = sideX (sin t) := by
  have h : 101 - 100 * sin t ^ 2 = 1 + 100 * cos t ^ 2 := by
    linarith [sin_sq_add_cos_sq t]
  have hpos : (0 : ℝ) < 1 + 100 * cos t ^ 2 := by positivity
  rw [sideX, h, edgeRadius, edgeCos, sq_width, ← width]
  field_simp
  ring

/-- The derivative of `sideX`. -/
def sideXDeriv (S : ℝ) : ℝ :=
  -20 / 101 * (√(101 - 100 * S ^ 2) - 100 * S ^ 2 / √(101 - 100 * S ^ 2)) *
      (1 - 2 / (101 - 100 * S ^ 2)) -
    (2 - 20 / 101 * (S * √(101 - 100 * S ^ 2))) * (400 * S / (101 - 100 * S ^ 2) ^ 2)

theorem hasDerivAt_sideX {S : ℝ} (hS : 100 * S ^ 2 < 101) :
    HasDerivAt sideX (sideXDeriv S) S := by
  have hq : 0 < 101 - 100 * S ^ 2 := by linarith
  have h1 : HasDerivAt (fun S : ℝ => 101 - 100 * S ^ 2) (-200 * S) S :=
    (((hasDerivAt_pow 2 S).const_mul 100).const_sub 101).congr_deriv (by simp; ring)
  refine ((((hasDerivAt_id S).mul (h1.sqrt hq.ne')).const_mul (20 / 101)).const_sub 2 |>.mul
    (((hasDerivAt_const S (2 : ℝ)).div h1 hq.ne').const_sub 1)).congr_deriv ?_
  have := (sqrt_pos.2 hq).ne'
  simp only [id_eq, sideXDeriv, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

theorem sideXDeriv_neg {S : ℝ} (hS : |S| ≤ 4 / 25) : sideXDeriv S < 0 := by
  obtain ⟨hl, hu⟩ := abs_le.1 hS
  have hS2 : S ^ 2 ≤ 16 / 625 := by nlinarith
  set q := 101 - 100 * S ^ 2 with hq
  have hq1 : 98 ≤ q := by linarith
  have hq2 : q ≤ 101 := by linarith [sq_nonneg S]
  have hw : 9 ≤ √q := le_sqrt_of_sq_le (by linarith)
  have hw2 : √q ≤ 11 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have a1 : 100 * S ^ 2 / √q ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have a2 : 9 / 10 ≤ 1 - 2 / q := by
    have : 2 / q ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have a3 : |400 * S / q ^ 2| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < q ^ 2), div_le_iff₀ (by positivity), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 400)]
    nlinarith
  have a4 : |2 - 20 / 101 * (S * √q)| ≤ 3 := by
    have : |S * √q| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg q)]
      nlinarith [abs_nonneg S]
    obtain ⟨b1, b2⟩ := abs_le.1 this
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a5 : |(2 - 20 / 101 * (S * √q)) * (400 * S / q ^ 2)| ≤ 3 / 100 := by
    rw [abs_mul]
    nlinarith [mul_le_mul a4 a3 (abs_nonneg _) (by norm_num)]
  have a6 : 1 ≤ 20 / 101 * (√q - 100 * S ^ 2 / √q) := by linarith
  have a7 : 9 / 10 ≤ 20 / 101 * (√q - 100 * S ^ 2 / √q) * (1 - 2 / q) := by nlinarith
  rw [sideXDeriv, ← hq]
  linarith [(abs_le.1 a5).1]

theorem strictAntiOn_sideX : StrictAntiOn sideX (Icc (-(4 / 25)) (4 / 25)) := by
  have hb : ∀ S ∈ Icc (-(4 / 25 : ℝ)) (4 / 25), 100 * S ^ 2 < 101 := fun S hS => by
    nlinarith [hS.1, hS.2]
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun S hS => (hasDerivAt_sideX (hb S hS)).continuousAt.continuousWithinAt) fun S hS => ?_
  have hS' := interior_subset hS
  rw [(hasDerivAt_sideX (hb S hS')).deriv]
  exact sideXDeriv_neg (abs_le.2 hS')

theorem sin_mem_of_inSide (h : InSide t) : sin t ∈ Icc (-(4 / 25 : ℝ)) (4 / 25) := by
  obtain ⟨hl, hh⟩ := edgeCurve_mem t
  obtain ⟨h1, h3, -, hz', h2⟩ := torus_bounds hl
  simp only [levelFun] at hl
  simp only [holeFun] at hh
  have hz : 0 < edgeCurve t 2 := by rw [edgeCurve_two]; linarith [h.2]
  obtain ⟨hx1, hx2⟩ := abs_le.1 h.1
  rw [← edgeCurve_zero] at hx1 hx2
  have e0 : edgeCurve t 0 ≤ radius (edgeCurve t) := by nlinarith [radius_pos (edgeCurve t)]
  have e1 : radius (edgeCurve t) - edgeCurve t 0 ≤ 12 / 101 := by
    nlinarith [mul_nonneg (sub_nonneg.2 e0) hz.le]
  have e2 : 19 / 20 ≤ edgeCurve t 2 := by
    have h5 : (radius (edgeCurve t) - 2) ^ 2 ≤ 1 / 20 := by nlinarith
    nlinarith
  rw [edgeCurve_two] at e2
  have : sin t ^ 2 ≤ (4 / 25) ^ 2 := by linarith [sin_sq_add_cos_sq t]
  exact abs_le.1 (abs_le_of_sq_le_sq this (by norm_num))

theorem cos_ne_zero_of_inSide (h : InSide t) : cos t ≠ 0 := fun h0 => by
  have h2 := h.2
  rw [h0] at h2
  norm_num at h2

theorem sideY_sq_le (h : InSide t) : sideCoord t ^ 2 ≤ 9 / 40 := by
  have hp := edgeCurve_mem t
  obtain ⟨hl, hh⟩ := hp
  obtain ⟨h1, h3, -, hz', h2⟩ := torus_bounds hl
  simp only [levelFun] at hl
  simp only [holeFun] at hh
  have hz : 0 < edgeCurve t 2 := by rw [edgeCurve_two]; linarith [h.2]
  obtain ⟨hx1, hx2⟩ := abs_le.1 h.1
  rw [← edgeCurve_zero] at hx1 hx2
  set x := edgeCurve t 0
  set r := radius (edgeCurve t)
  have e0 : x ≤ r := by nlinarith [radius_pos (edgeCurve t)]
  have d0 : 0 ≤ r - x := by linarith
  have e1 : r - x ≤ 12 / 101 := by nlinarith [mul_nonneg d0 hz.le]
  have e2 : 19 / 20 ≤ edgeCurve t 2 := by
    have h5 : (r - 2) ^ 2 ≤ 1 / 20 := by nlinarith
    nlinarith
  have e3 : r - x ≤ 23 / 500 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 39 / 20 ≤ 1 + edgeCurve t 2 by linarith) d0]
  have e4 : edgeCurve t 1 ^ 2 ≤ 11 / 50 := by
    nlinarith [mul_le_mul e3 (show r + x ≤ 433 / 100 by linarith) (by linarith) (by norm_num)]
  have e5 : sideHeight x ≤ 1 := sqrt_le_one.2 (by linarith [sq_nonneg (x - 2)])
  have e6 : 19 / 20 ≤ sideHeight x := le_sqrt_of_sq_le (by nlinarith [sq_le_sq' hx1 hx2])
  have e7 : sideOffset t ^ 2 ≤ 1 / 400 := by
    have : sideOffset t = edgeCurve t 2 - sideHeight x := rfl
    rw [this]
    nlinarith [sq_le_sq' (show -(1 / 20) ≤ edgeCurve t 2 - sideHeight x by linarith)
      (show edgeCurve t 2 - sideHeight x ≤ 1 / 20 by linarith)]
  have e8 : sideCoord t ^ 2 + (edgeRadius t * edgeSin t * sin (sideTurn t) +
      sideOffset t * cos (sideTurn t)) ^ 2 = edgeCurve t 1 ^ 2 + sideOffset t ^ 2 := by
    rw [sideCoord, edgeCurve_one]
    linear_combination ((edgeRadius t * edgeSin t) ^ 2 + sideOffset t ^ 2) *
      sin_sq_add_cos_sq (sideTurn t)
  nlinarith [sq_nonneg (edgeRadius t * edgeSin t * sin (sideTurn t) +
      sideOffset t * cos (sideTurn t))]

theorem lt_edgeCurve_one_sq (hx : |edgeCurve t 0 - 2| ≤ 1 / 10) (hz : 200 * cos t ^ 2 ≤ 99) :
    9 / 40 < edgeCurve t 1 ^ 2 := by
  obtain ⟨hl, -⟩ := edgeCurve_mem t
  have hh := holeFun_edgeCurve t
  obtain ⟨h1, h3, hz0, -, h2⟩ := torus_bounds hl
  simp only [holeFun] at hh
  have hz' : edgeCurve t 2 ≤ 0 := by rw [edgeCurve_two]; linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have e0 : edgeCurve t 0 ≤ radius (edgeCurve t) := by nlinarith [radius_pos (edgeCurve t)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 + edgeCurve t 2 ≤ 1 by linarith)
    (sub_nonneg.2 e0)]

/-- The vertical projection of the edge of the untwisted bands is injective. -/
theorem trig_eq_of_edge_planar (h0 : edgeCurve s 0 = edgeCurve t 0)
    (h1 : edgeCurve s 1 = edgeCurve t 1) : sin s = sin t ∧ cos s = cos t := by
  have hr : radius (edgeCurve s) = radius (edgeCurve t) := by
    rw [← sq_eq_sq₀ (radius_pos _).le (radius_pos _).le,
      (torus_bounds (levelFun_edgeCurve s)).2.2.2.2, (torus_bounds (levelFun_edgeCurve t)).2.2.2.2,
      h0, h1]
  obtain ⟨a, b⟩ := cos_sin_edgeCurve s
  obtain ⟨c, d⟩ := cos_sin_edgeCurve t
  rw [h0, h1, hr, ← c] at a
  rw [hr, show width s = width t by rw [width, width, a], ← d] at b
  exact ⟨b, a⟩

theorem edgeRadius_sub_two (t : ℝ) : edgeRadius t - 2 = -(20 * sin t * width t / 101) := by
  rw [edgeRadius]; ring

theorem width_congr (h : cos s = cos t) : width s = width t := by rw [width, width, h]

theorem edgeSin_congr (h : cos s = cos t) : edgeSin s = edgeSin t := by
  rw [edgeSin, edgeSin, h, width_congr h]

theorem edgeCos_congr (h : cos s = cos t) : edgeCos s = edgeCos t := by
  rw [edgeCos, edgeCos, h, width_congr h]

theorem cos_eq_of_edge_angle (h0 : edgeCos s = edgeCos t) (h1 : edgeSin s = edgeSin t) :
    cos s = cos t := by
  have hs := (width_pos s).ne'
  have ht := (width_pos t).ne'
  have hw : width s ^ 2 = width t ^ 2 := by
    rw [edgeCos, edgeCos, show 100 * cos s ^ 2 - 1 = width s ^ 2 - 2 by rw [sq_width]; ring,
      show 100 * cos t ^ 2 - 1 = width t ^ 2 - 2 by rw [sq_width]; ring] at h0
    field_simp at h0
    linarith
  rw [edgeSin, edgeSin, hw] at h1
  field_simp at h1
  linarith

/-- **The double points of the projection** lie in the slabs, where the band is turned through
an odd multiple of a right angle. -/
theorem double_point (h0 : twistedEdge n s 0 = twistedEdge n t 0)
    (h1 : twistedEdge n s 1 = twistedEdge n t 1) (hne : ¬(sin s = sin t ∧ cos s = cos t)) :
    (InBottom s ∧ cos t = cos s ∧ sin t = -sin s ∧
      cos (2 * π * n * smoothTransition (edgeSin s + 1 / 2)) = 0) ∨
    (InSide s ∧ sin t = sin s ∧ cos t = -cos s ∧ cos (sideTurn s) = 0) := by
  by_cases hA : InBottom s
  · left
    have hA' : InBottom t := twistedEdge_zero_neg_iff.1 (h0 ▸ twistedEdge_zero_neg_iff.2 hA)
    rw [twistedEdge_bottom hA, twistedEdge_bottom hA'] at h0 h1
    have h0' : bottomCoord n s * edgeCos s = bottomCoord n t * edgeCos t := h0
    have h1' : bottomCoord n s * edgeSin s = bottomCoord n t * edgeSin t := h1
    have hs := one_lt_bottomCoord (n := n) hA
    have ht := one_lt_bottomCoord (n := n) hA'
    have hR : bottomCoord n s = bottomCoord n t := by
      refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
      linear_combination (bottomCoord n s * edgeCos s + bottomCoord n t * edgeCos t) * h0' +
        (bottomCoord n s * edgeSin s + bottomCoord n t * edgeSin t) * h1' -
        bottomCoord n s ^ 2 * edgeCos_sq_add_edgeSin_sq s +
        bottomCoord n t ^ 2 * edgeCos_sq_add_edgeSin_sq t
    have hc : cos s = cos t := cos_eq_of_edge_angle
      (mul_left_cancel₀ (show bottomCoord n t ≠ 0 by linarith) (hR ▸ h0'))
      (mul_left_cancel₀ (show bottomCoord n t ≠ 0 by linarith) (hR ▸ h1'))
    have hsin : sin t = -sin s := by
      have : (sin t - sin s) * (sin t + sin s) = 0 := by
        linear_combination sin_sq_add_cos_sq t - sin_sq_add_cos_sq s + (cos s + cos t) * hc
      rcases mul_eq_zero.1 this with h | h
      · exact absurd ⟨by linarith, hc⟩ hne
      · linarith
    refine ⟨hA, hc.symm, hsin, ?_⟩
    unfold bottomCoord at hR
    rw [edgeRadius_sub_two, edgeRadius_sub_two, edgeSin_congr hc, hc, width_congr hc, hsin] at hR
    rw [edgeSin_congr hc]
    have hs0 : sin s ≠ 0 := fun h => hne ⟨by rw [hsin, h, neg_zero], hc⟩
    have hp : sin s * width t ≠ 0 := mul_ne_zero hs0 (width_pos t).ne'
    have h2 : (sin s * width t) *
        cos (2 * π * n * smoothTransition (edgeSin t + 1 / 2)) = 0 := by
      linear_combination (-101 / 40 : ℝ) * hR
    exact (mul_eq_zero.1 h2).resolve_left hp
  right
  have hA' : ¬InBottom t := fun h =>
    hA (twistedEdge_zero_neg_iff.1 (h0.symm ▸ twistedEdge_zero_neg_iff.2 h))
  by_cases hB : InSide s
  · by_cases hB' : InSide t
    · rw [twistedEdge_side hB, twistedEdge_side hB'] at h0 h1
      have h0' : edgeRadius s * edgeCos s = edgeRadius t * edgeCos t := h0
      have h1' : sideCoord s = sideCoord t := h1
      rw [edge_zero_eq_sideX, edge_zero_eq_sideX] at h0'
      have hS := strictAntiOn_sideX.injOn (sin_mem_of_inSide hB) (sin_mem_of_inSide hB') h0'
      have hC : cos t = -cos s := by
        have : (cos t - cos s) * (cos t + cos s) = 0 := by
          linear_combination sin_sq_add_cos_sq t - sin_sq_add_cos_sq s + (sin s + sin t) * hS
        rcases mul_eq_zero.1 this with h | h
        · exact absurd ⟨hS, by linarith⟩ hne
        · linarith
      refine ⟨hB, hS.symm, hC, ?_⟩
      have hw : width t = width s := by rw [width, width, hC, neg_sq]
      have hr : edgeRadius t = edgeRadius s := by rw [edgeRadius, edgeRadius, hw, hS]
      have hx : edgeCos t = edgeCos s := by rw [edgeCos, edgeCos, hw, hC, neg_sq]
      have hy : edgeSin t = -edgeSin s := by rw [edgeSin, edgeSin, hw, hC]; ring
      have hsc : sideTurn t = sideTurn s := by rw [sideTurn, sideTurn, hr, hx]
      have ho : sideOffset t = sideOffset s := by rw [sideOffset, sideOffset, hr, hx, hC, neg_sq]
      rw [sideCoord, sideCoord, hsc, ho, hr, hy] at h1'
      have hne' : edgeRadius s * edgeSin s ≠ 0 := by
        refine mul_ne_zero (by linarith [one_le_edgeRadius s]) ?_
        rw [edgeSin]
        exact div_ne_zero (mul_ne_zero (by norm_num) (cos_ne_zero_of_inSide hB))
          (pow_pos (width_pos s) 2).ne'
      have h2 : edgeRadius s * edgeSin s * cos (sideTurn s) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hne'
    · rw [twistedEdge_side hB, twistedEdge_fixed hA' hB'] at h0 h1
      have h0' : edgeRadius s * edgeCos s = edgeCurve t 0 := h0
      have h1' : sideCoord s = edgeCurve t 1 := h1
      have hx : |edgeCurve t 0 - 2| ≤ 1 / 10 := h0' ▸ hB.1
      have hz : 200 * cos t ^ 2 ≤ 99 := not_lt.1 fun hz => hB' ⟨hx, hz⟩
      have := lt_edgeCurve_one_sq hx hz
      rw [← h1'] at this
      linarith [sideY_sq_le hB]
  · by_cases hB' : InSide t
    · rw [twistedEdge_fixed hA hB, twistedEdge_side hB'] at h0 h1
      have h0' : edgeCurve s 0 = edgeRadius t * edgeCos t := h0
      have h1' : edgeCurve s 1 = sideCoord t := h1
      have hx : |edgeCurve s 0 - 2| ≤ 1 / 10 := h0' ▸ hB'.1
      have hz : 200 * cos s ^ 2 ≤ 99 := not_lt.1 fun hz => hB ⟨hx, hz⟩
      have := lt_edgeCurve_one_sq hx hz
      rw [h1'] at this
      linarith [sideY_sq_le hB']
    · rw [twistedEdge_fixed hA hB, twistedEdge_fixed hA' hB'] at h0 h1
      exact absurd (trig_eq_of_edge_planar h0 h1) hne

end Knot.TwistModel
