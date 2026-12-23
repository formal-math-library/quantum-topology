/-
The twisted edge as a knot and the signs of the crossings of its projection.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistEdge

/-!
# The crossings of the twisted edge

The edge of the twisted bands is a knot whose vertical projection is an immersion.  Where a band
is turned through an odd multiple of a right angle the projection has a crossing; this file
computes which passage is the upper one and the sign of the crossing.

## Main results

* `Knot.TwistModel.twistedKnot`: the knot.
* `Knot.TwistModel.planar_velocity_ne_zero`: its projection is an immersion.
* `Knot.TwistModel.bottom_crossing`, `Knot.TwistModel.side_crossing`: the crossings.
-/

open scoped Manifold ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

variable {n : ℤ} {s t : ℝ}

theorem edgeCurve_mem_twistDomain (t : ℝ) : edgeCurve t ∈ twistDomain :=
  surface_subset_twistDomain (edgeCurve_mem t)

theorem contDiff_twistedEdge (n : ℤ) : ContDiff ℝ ∞ (twistedEdge n) :=
  (contDiffOn_twist n (-1)).comp_contDiff contDiff_edgeCurve edgeCurve_mem_twistDomain

theorem twistedEdge_deriv_ne_zero (n : ℤ) (t : ℝ) : deriv (twistedEdge n) t ≠ 0 := by
  intro h
  have h1 : HasDerivAt (twistedEdge n) 0 t :=
    h ▸ ((contDiff_twistedEdge n).differentiable (by simp) t).hasDerivAt
  have h2 : HasFDerivAt (twist (-n) 1) (fderiv ℝ (twist (-n) 1) (twistedEdge n t))
      (twistedEdge n t) :=
    (((contDiffOn_twist (-n) 1).contDiffAt (isOpen_twistDomain.mem_nhds
      (twist_mem n (-1) (edgeCurve_mem_twistDomain t)))).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  rw [map_zero, show twist (-n) 1 ∘ twistedEdge n = edgeCurve from
    funext fun s => twist_neg_twist n (-1) _] at h3
  exact edgeVelocity_ne_zero t ((hasDerivAt_edgeCurve t).unique h3)

/-- The knot that is the edge of the twisted bands. -/
def twistedKnot (n : ℤ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => twistedEdge n) (fun _ => contDiff_twistedEdge n)
    (fun _ t => congrArg (twist n (-1)) (periodic_edgeCurve t))
    (fun _ t => twistedEdge_deriv_ne_zero n t)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, edgeCurve_injective
      (Function.LeftInverse.injective (twist_neg_twist n (-1)) h)⟩)

theorem hasDerivAt_twistedEdge_apply (n : ℤ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => twistedEdge n s i) (deriv (twistedEdge n) t i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_twistedEdge n).differentiable (by simp) t).hasDerivAt

/-- The angular velocity of the edge about the axis. -/
theorem edge_angular (t : ℝ) :
    edgeCos t * (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4) -
      edgeSin t * (-400 * cos t * sin t / width t ^ 4) = -20 * sin t / width t ^ 2 := by
  have := (width_pos t).ne'
  rw [edgeCos, edgeSin]
  field_simp
  rw [show width t ^ 4 = (width t ^ 2) ^ 2 by ring, sq_width]
  ring

/-- The derivative of the turning angle of the first slab. -/
def bottomTurnDeriv (n : ℤ) (t : ℝ) : ℝ :=
  2 * π * n * (deriv smoothTransition (edgeSin t + 1 / 2) *
    (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4))

/-- The derivative of the distance to the axis in the first slab. -/
def bottomCoordDeriv (n : ℤ) (t : ℝ) : ℝ :=
  let α := 2 * π * n * smoothTransition (edgeSin t + 1 / 2)
  edgeRadiusDeriv t * cos α + (edgeRadius t - 2) * (-sin α * bottomTurnDeriv n t) -
    (-400 * cos t * sin t / 101 * sin α +
      ((200 * cos t ^ 2 - 99) / 101 + 1) * (cos α * bottomTurnDeriv n t))

theorem hasDerivAt_edgeHeight (t : ℝ) :
    HasDerivAt (fun s => (200 * cos s ^ 2 - 99) / 101) (-400 * cos t * sin t / 101) t := by
  refine ((((hasDerivAt_cos t).pow 2).const_mul 200).sub_const 99).div_const 101 |>.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_bottomCoord (n : ℤ) (t : ℝ) :
    HasDerivAt (bottomCoord n) (bottomCoordDeriv n t) t := by
  have hA : HasDerivAt (fun s => 2 * π * n * smoothTransition (edgeSin s + 1 / 2))
      (bottomTurnDeriv n t) t :=
    ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp t
      ((hasDerivAt_edgeSin t).add_const (1 / 2))).const_mul _
  exact ((((hasDerivAt_edgeRadius t).sub_const 2).mul hA.cos).const_add 2).sub
    (((hasDerivAt_edgeHeight t).add_const 1).mul hA.sin)

theorem bottom_velocity (h : InBottom t) :
    deriv (twistedEdge n) t 0 = bottomCoordDeriv n t * edgeCos t +
        bottomCoord n t * (-400 * cos t * sin t / width t ^ 4) ∧
      deriv (twistedEdge n) t 1 = bottomCoordDeriv n t * edgeSin t +
        bottomCoord n t * (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4) := by
  have hev : ∀ᶠ s in 𝓝 t, InBottom s :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
  refine ⟨(hasDerivAt_twistedEdge_apply n t 0).unique
    (((hasDerivAt_bottomCoord n t).mul (hasDerivAt_edgeCos t)).congr_of_eventuallyEq ?_),
    (hasDerivAt_twistedEdge_apply n t 1).unique
    (((hasDerivAt_bottomCoord n t).mul (hasDerivAt_edgeSin t)).congr_of_eventuallyEq ?_)⟩
  all_goals
    filter_upwards [hev] with s hs
    rw [twistedEdge_bottom hs]
    rfl

/-- The derivative of the first coordinate of the edge. -/
def edgeXDeriv (t : ℝ) : ℝ := sideXDeriv (sin t) * cos t

theorem hasDerivAt_edgeX (t : ℝ) :
    HasDerivAt (fun s => edgeRadius s * edgeCos s) (edgeXDeriv t) t := by
  have h := (hasDerivAt_sideX (S := sin t) (by nlinarith [sin_sq_le_one t])).comp t
    (hasDerivAt_sin t)
  exact h.congr_of_eventuallyEq (Eventually.of_forall edge_zero_eq_sideX)

/-- The derivative of the distance of the edge above the upper semicircle. -/
def sideOffsetDeriv (t : ℝ) : ℝ :=
  -400 * cos t * sin t / 101 -
    -(edgeRadius t * edgeCos t - 2) / sideHeight (edgeRadius t * edgeCos t) * edgeXDeriv t

/-- The derivative of the turning angle of the second slab. -/
def sideTurnDeriv (t : ℝ) : ℝ :=
  -(2 * π) * (deriv smoothTransition (5 * (edgeRadius t * edgeCos t) - 19 / 2) *
    (5 * edgeXDeriv t))

/-- The derivative of the second coordinate in the second slab. -/
def sideCoordDeriv (t : ℝ) : ℝ :=
  (edgeRadiusDeriv t * edgeSin t +
      edgeRadius t * (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4)) * cos (sideTurn t) +
    edgeRadius t * edgeSin t * (-sin (sideTurn t) * sideTurnDeriv t) -
    (sideOffsetDeriv t * sin (sideTurn t) + sideOffset t * (cos (sideTurn t) * sideTurnDeriv t))

theorem hasDerivAt_sideCoord (h : |edgeRadius t * edgeCos t - 2| < 1 / 2) :
    HasDerivAt sideCoord (sideCoordDeriv t) t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hq : 0 < 1 - (edgeRadius t * edgeCos t - 2) ^ 2 := by nlinarith
  have hW : HasDerivAt sideOffset (sideOffsetDeriv t) t := by
    refine ((hasDerivAt_edgeHeight t).sub
      ((((((hasDerivAt_edgeX t).sub_const 2).pow 2).const_sub 1).sqrt hq.ne'))).congr_deriv ?_
    rw [sideOffsetDeriv, sideHeight]
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hB : HasDerivAt sideTurn (sideTurnDeriv t) t :=
    ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp t
      (((hasDerivAt_edgeX t).const_mul 5).sub_const (19 / 2))).const_mul _
  exact (((hasDerivAt_edgeRadius t).mul (hasDerivAt_edgeSin t)).mul hB.cos).sub (hW.mul hB.sin)

theorem side_velocity (h : InSide t) :
    deriv (twistedEdge n) t 0 = edgeXDeriv t ∧ deriv (twistedEdge n) t 1 = sideCoordDeriv t := by
  have hev : ∀ᶠ s in 𝓝 t, edgeCurve s ∈ sideRegion :=
    contDiff_edgeCurve.continuous.continuousAt.preimage_mem_nhds
      (isOpen_sideRegion.mem_nhds (mem_sideRegion_edge h))
  refine ⟨(hasDerivAt_twistedEdge_apply n t 0).unique
      ((hasDerivAt_edgeX t).congr_of_eventuallyEq ?_),
    (hasDerivAt_twistedEdge_apply n t 1).unique
      ((hasDerivAt_sideCoord (lt_of_le_of_lt h.1 (by norm_num))).congr_of_eventuallyEq ?_)⟩
  · filter_upwards [hev] with s hs
    rw [twistedEdge, twist_of_side hs]
    rfl
  · filter_upwards [hev] with s hs
    rw [twistedEdge, twist_of_side hs]
    have : sideAngle (-1 : ℤ) (edgeCurve s) = sideTurn s := by
      rw [sideAngle, sideTurn, edgeCurve_zero]; push_cast; ring
    show edgeCurve s 1 * cos (sideAngle (-1 : ℤ) (edgeCurve s)) - _ * sin _ = _
    rw [this]
    rfl

theorem fixed_velocity (hA : ¬InBottom t) (hB : ¬InSide t) :
    deriv (twistedEdge n) t = edgeVelocity t := by
  rw [← (hasDerivAt_edgeCurve t).deriv]
  refine EventuallyEq.deriv_eq ?_
  exact contDiff_edgeCurve.continuous.continuousAt.eventually
    (twist_eventuallyEq_of_outer n (-1) (mem_outerRegion_edge hA hB))

/-- The projection of the twisted edge is an immersion. -/
theorem planar_velocity_ne_zero (n : ℤ) (t : ℝ) :
    deriv (twistedEdge n) t 0 ≠ 0 ∨ deriv (twistedEdge n) t 1 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  have hw := width_pos t
  by_cases hA : InBottom t
  · obtain ⟨e0, e1⟩ := bottom_velocity (n := n) hA
    rw [e0] at h0
    rw [e1] at h1
    have key : bottomCoord n t * (-20 * sin t / width t ^ 2) = 0 := by
      rw [← edge_angular t]
      linear_combination edgeCos t * h1 - edgeSin t * h0
    have hR := one_lt_bottomCoord (n := n) hA
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have : sin t = 0 := by simpa [hw.ne'] using h
      unfold InBottom at hA
      nlinarith [sin_sq_add_cos_sq t]
  by_cases hB : InSide t
  · rw [(side_velocity hB).1, edgeXDeriv] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact (sideXDeriv_neg (abs_le.2 (sin_mem_of_inSide hB))).ne h
    · exact cos_ne_zero_of_inSide hB h
  rw [fixed_velocity hA hB] at h0 h1
  have h0' : edgeRadiusDeriv t * edgeCos t +
      edgeRadius t * (-400 * cos t * sin t / width t ^ 4) = 0 := h0
  have h1' : edgeRadiusDeriv t * edgeSin t +
      edgeRadius t * (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4) = 0 := h1
  have key : edgeRadius t * (-20 * sin t / width t ^ 2) = 0 := by
    rw [← edge_angular t]
    linear_combination edgeCos t * h1' - edgeSin t * h0'
  rcases mul_eq_zero.1 key with h | h
  · linarith [one_le_edgeRadius t]
  · have hs : sin t = 0 := by simpa [hw.ne'] using h
    have hc1 : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    have hc0 : cos t ≠ 0 := fun h => by rw [h] at hc1; norm_num at hc1
    have hE : edgeCos t = 99 / 101 := by rw [edgeCos, sq_width, hc1]; norm_num
    simp [hs, edgeRadiusDeriv, hE, hw.ne', hc0] at h0'

/-- **A crossing of the first slab**: the passage `s` is the upper one and the sign of the
crossing is opposite to that of `n`. -/
theorem bottom_crossing (hn : n ≠ 0) (hA : InBottom s) (hc : cos t = cos s) (hs : sin t = -sin s)
    (hu : edgeSin s + 1 / 2 ∈ Ioo (0 : ℝ) 1)
    (h0 : cos (2 * π * n * smoothTransition (edgeSin s + 1 / 2)) = 0)
    (hup : sin s * sin (2 * π * n * smoothTransition (edgeSin s + 1 / 2)) < 0) :
    twistedEdge n s 0 = twistedEdge n t 0 ∧ twistedEdge n s 1 = twistedEdge n t 1 ∧
      twistedEdge n t 2 < twistedEdge n s 2 ∧
      (deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0) * n < 0 := by
  have hA' : InBottom t := by unfold InBottom at hA ⊢; rwa [hc]
  have hw := width_congr hc
  have hrs := edgeRadius_sub_two s
  have hrt : edgeRadius t - 2 = -(edgeRadius s - 2) := by
    rw [edgeRadius_sub_two, edgeRadius_sub_two, hs, hw]; ring
  have hR : bottomCoord n t = bottomCoord n s := by
    simp only [bottomCoord, edgeSin_congr hc, hrt, hc, h0, mul_zero]
  obtain ⟨s0, s1⟩ := bottom_velocity (n := n) hA
  obtain ⟨t0, t1⟩ := bottom_velocity (n := n) hA'
  have hRpos := one_lt_bottomCoord (n := n) hA
  have hσ := deriv_smoothTransition_pos hu.1 hu.2
  have hwp := width_pos s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twistedEdge_bottom hA, twistedEdge_bottom hA']
    show _ * _ = _ * _
    rw [hR, edgeCos_congr hc]
  · rw [twistedEdge_bottom hA, twistedEdge_bottom hA']
    show _ * _ = _ * _
    rw [hR, edgeSin_congr hc]
  · rw [twistedEdge_bottom hA, twistedEdge_bottom hA']
    show bottomHeight n t < bottomHeight n s
    simp only [bottomHeight, edgeSin_congr hc, hrt, hc, h0, mul_zero, hrs]
    nlinarith [mul_pos hwp (neg_pos.2 hup)]
  · set a := sin (2 * π * n * smoothTransition (edgeSin s + 1 / 2)) with ha
    have key : deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0 =
        (n : ℝ) * (sin s * a) * (32000 * π * bottomCoord n s * sin s ^ 2 *
          deriv smoothTransition (edgeSin s + 1 / 2) * (1 - 100 * cos s ^ 2) /
          (101 * width s ^ 5)) := by
      have e := edge_angular s
      have es : bottomCoordDeriv n s = -a * ((edgeRadius s - 2) * bottomTurnDeriv n s +
          -400 * cos s * sin s / 101) := by
        rw [bottomCoordDeriv, h0, ← ha]; ring
      have hd : bottomTurnDeriv n t = -bottomTurnDeriv n s := by
        simp only [bottomTurnDeriv, edgeSin_congr hc, hs, hc, hw]; ring
      have et : bottomCoordDeriv n t = -a * ((edgeRadius s - 2) * bottomTurnDeriv n s -
          -400 * cos s * sin s / 101) := by
        simp only [bottomCoordDeriv, edgeSin_congr hc, hd, hrt, hc, h0, hs, ← ha]; ring
      have c1 : deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
          deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0 =
          -(bottomCoord n s * (-20 * sin s / width s ^ 2)) *
            (bottomCoordDeriv n s + bottomCoordDeriv n t) := by
        rw [s0, s1, t0, t1, hR, edgeCos_congr hc, edgeSin_congr hc, hs, hc, hw, ← e]
        ring
      rw [c1, es, et, hrs, bottomTurnDeriv]
      field_simp
      ring
    rw [key]
    unfold InBottom at hA
    have hP : 0 < 32000 * π * bottomCoord n s * sin s ^ 2 *
        deriv smoothTransition (edgeSin s + 1 / 2) * (1 - 100 * cos s ^ 2) /
        (101 * width s ^ 5) := by
      have : 0 < sin s ^ 2 := by
        have := sin_sq_add_cos_sq s
        linarith
      have : 0 < 1 - 100 * cos s ^ 2 := by linarith
      have : 0 < bottomCoord n s := by linarith
      positivity
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_pos (mul_pos hn2 (neg_pos.2 hup)) hP]

/-- **A crossing of the second slab**: the passage `s` is the upper one and the crossing is
positive. -/
theorem side_crossing (hB : InSide s) (hs : sin t = sin s) (hc : cos t = -cos s)
    (hu : 5 * (edgeRadius s * edgeCos s) - 19 / 2 ∈ Ioo (0 : ℝ) 1)
    (h0 : cos (sideTurn s) = 0) (hup : 0 < edgeRadius s * edgeSin s * sin (sideTurn s)) :
    twistedEdge n s 0 = twistedEdge n t 0 ∧ twistedEdge n s 1 = twistedEdge n t 1 ∧
      twistedEdge n t 2 < twistedEdge n s 2 ∧
      0 < deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0 := by
  have hw : width t = width s := by rw [width, width, hc, neg_sq]
  have hr : edgeRadius t = edgeRadius s := by rw [edgeRadius, edgeRadius, hw, hs]
  have hx : edgeCos t = edgeCos s := by rw [edgeCos, edgeCos, hw, hc, neg_sq]
  have hy : edgeSin t = -edgeSin s := by rw [edgeSin, edgeSin, hw, hc]; ring
  have hB' : InSide t := by unfold InSide at hB ⊢; rwa [hr, hx, hc, neg_sq]
  have hsc : sideTurn t = sideTurn s := by rw [sideTurn, sideTurn, hr, hx]
  have ho : sideOffset t = sideOffset s := by rw [sideOffset, sideOffset, hr, hx, hc, neg_sq]
  obtain ⟨s0, s1⟩ := side_velocity (n := n) hB
  obtain ⟨t0, t1⟩ := side_velocity (n := n) hB'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twistedEdge_side hB, twistedEdge_side hB']
    show _ * _ = _ * _
    rw [hr, hx]
  · rw [twistedEdge_side hB, twistedEdge_side hB']
    show sideCoord s = sideCoord t
    simp only [sideCoord, hr, hy, hsc, ho, h0, mul_zero]
  · rw [twistedEdge_side hB, twistedEdge_side hB']
    show sideTop t < sideTop s
    simp only [sideTop, hr, hx, hy, hsc, ho, h0, mul_zero]
    linarith
  · have hdx : edgeXDeriv t = -edgeXDeriv s := by rw [edgeXDeriv, edgeXDeriv, hs, hc]; ring
    have hdt : sideTurnDeriv t = -sideTurnDeriv s := by
      rw [sideTurnDeriv, sideTurnDeriv, hdx, hr, hx]; ring
    have hdo : sideOffsetDeriv t = -sideOffsetDeriv s := by
      rw [sideOffsetDeriv, sideOffsetDeriv, hdx, hr, hx, hs, hc]; ring
    have hσ := deriv_smoothTransition_pos hu.1 hu.2
    have hX : edgeXDeriv s ≠ 0 := mul_ne_zero
      (sideXDeriv_neg (abs_le.2 (sin_mem_of_inSide hB))).ne (cos_ne_zero_of_inSide hB)
    have key : deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0 =
        20 * π * deriv smoothTransition (5 * (edgeRadius s * edgeCos s) - 19 / 2) *
          edgeXDeriv s ^ 2 * (edgeRadius s * edgeSin s * sin (sideTurn s)) := by
      rw [s0, s1, t0, t1, hdx]
      simp only [sideCoordDeriv, hdt, hdo, hsc, ho, h0, hr, hy]
      rw [sideTurnDeriv]
      ring
    rw [key]
    positivity

end Knot.TwistModel
