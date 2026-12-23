/-
The unit circle with a meridian circle is the Hopf link.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.FlatDisc

/-!
# The unit circle with a meridian circle is the Hopf link

`Canon.UnknotTube.linkedPair` gives the unit circle of the plane, as the core of a tube, and a
meridian circle of that tube.  The two curves form a link, which is isotopic to the Hopf link
`Knot.hopfLink` with its second circle reversed.

## Main results

* `Published2.Links.HopfPair.isotopicB_hopfLink`
* `Published2.Links.HopfPair.unorientedEquivalent_hopfLink`
-/

noncomputable section

open Knot Set
open scoped Manifold ContDiff

namespace Published2.Links.HopfPair

/-- The factor `(√2 - sin s)⁻¹`, the distance of a point of the meridian circle from the third
axis. -/
def scale (s : ℝ) : ℝ := (√2 - Real.sin s)⁻¹

theorem sub_sin_pos (s : ℝ) : 0 < √2 - Real.sin s := by
  have h : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  linarith [Real.sin_le_one s]

/-- The factor is positive. -/
theorem scale_pos (s : ℝ) : 0 < scale s := inv_pos.2 (sub_sin_pos s)

/-- The factor is smooth. -/
theorem contDiff_scale : ContDiff ℝ ∞ scale :=
  (contDiff_const.sub Real.contDiff_sin).inv fun s => (sub_sin_pos s).ne'

/-- The derivative of the factor. -/
theorem hasDerivAt_scale (s : ℝ) : HasDerivAt scale (Real.cos s * scale s ^ 2) s := by
  have h := ((Real.hasDerivAt_sin s).const_sub (√2)).inv (sub_sin_pos s).ne'
  refine h.congr_deriv ?_
  simp only [scale]
  field_simp

/-- The motion of the meridian circle to a circle of the Hopf link, before a turn of the
parameter. -/
def round (u s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - u) * scale s + u * (1 + Real.sin s), 0, Real.cos s * ((1 - u) * scale s + u)]

/-- The motion of the pair of circles to the Hopf link. -/
def motion (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then !₂[Real.cos t, Real.sin t, 0] else round u (t + u * (Real.pi / 2))

/-- The motion is smooth. -/
theorem contDiff_motion (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => motion p.1 i p.2 := by
  rw [contDiff_euclidean]
  intro k
  have hs := contDiff_scale
  fin_cases i <;> fin_cases k <;> simp [motion, round] <;> fun_prop

/-- The curves of the motion are smooth. -/
theorem contDiff_motion_curve (u : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (motion u i) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  have h' := (contDiff_motion i).comp h
  exact h'

/-- A factor that stays positive during the motion. -/
theorem factor_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) : 0 < (1 - u) * scale s + u := by
  have := scale_pos s
  rcases hu.1.eq_or_lt with rfl | h
  · simpa
  · nlinarith [hu.2]

/-- During the motion the velocities do not vanish. -/
theorem deriv_round_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) : deriv (round u) s ≠ 0 := by
  have h0 : HasDerivAt (fun s => (1 - u) * scale s + u * (1 + Real.sin s))
      (Real.cos s * ((1 - u) * scale s ^ 2 + u)) s := by
    refine (((hasDerivAt_scale s).const_mul _).add
      (((Real.hasDerivAt_sin s).const_add 1).const_mul u)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s => Real.cos s * ((1 - u) * scale s + u))
      (-Real.sin s * ((1 - u) * scale s + u) + Real.cos s * ((1 - u) *
        (Real.cos s * scale s ^ 2))) s := 
    (Real.hasDerivAt_cos s).mul (((hasDerivAt_scale s).const_mul _).add_const u)
  have h : HasDerivAt (round u) !₂[Real.cos s * ((1 - u) * scale s ^ 2 + u), 0,
      -Real.sin s * ((1 - u) * scale s + u) + Real.cos s * ((1 - u) *
        (Real.cos s * scale s ^ 2))] s := by
    rw [hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact h0
    · exact hasDerivAt_const s (0 : ℝ)
    · exact h2
  rw [h.deriv]
  intro e
  have e0 : Real.cos s * ((1 - u) * scale s ^ 2 + u) = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp e) 0
  have e2 : -Real.sin s * ((1 - u) * scale s + u) + Real.cos s * ((1 - u) *
      (Real.cos s * scale s ^ 2)) = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp e) 2
  have hc : Real.cos s = 0 := by
    refine (mul_eq_zero.1 e0).resolve_right ?_
    have := scale_pos s
    rcases hu.1.eq_or_lt with rfl | h
    · simpa using this.ne'
    · have : 0 ≤ (1 - u) * scale s ^ 2 := mul_nonneg (by linarith [hu.2]) (sq_nonneg _)
      linarith
  rw [hc, zero_mul, add_zero, neg_mul, neg_eq_zero] at e2
  have hs : Real.sin s = 0 := (mul_eq_zero.1 e2).resolve_right (factor_pos hu s).ne'
  have := Real.sin_sq_add_cos_sq s
  rw [hc, hs] at this
  norm_num at this

/-- A point of the circle is determined by the angle up to whole turns. -/
theorem exists_turns {s t : ℝ} (hc : Real.cos s = Real.cos t) (hs : Real.sin s = Real.sin t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  (hopfCurve_injective (i := 0) (j := 0) (by simp [hopfCurve, hc, hs])).2

/-- During the motion the second circle has no double point. -/
theorem round_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ} (h : round u s = round u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (1 - u) * scale s + u * (1 + Real.sin s) = (1 - u) * scale t + u * (1 + Real.sin t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos s * ((1 - u) * scale s + u) = Real.cos t * ((1 - u) * scale t + u) :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hlt : ∀ {s t : ℝ}, Real.sin s < Real.sin t →
      (1 - u) * scale s + u * (1 + Real.sin s) < (1 - u) * scale t + u * (1 + Real.sin t) :=
    fun {s t} hst => by
      have hsc : scale s < scale t := by
        unfold scale
        exact inv_strictAnti₀ (sub_sin_pos t) (by linarith)
      rcases hu.1.eq_or_lt with rfl | h'
      · simpa using hsc
      · have := mul_le_mul_of_nonneg_left hsc.le (sub_nonneg.2 hu.2)
        have := mul_lt_mul_of_pos_left hst h'
        linarith
  have hs : Real.sin s = Real.sin t := by
    rcases lt_trichotomy (Real.sin s) (Real.sin t) with h' | h' | h'
    · exact absurd h0 (hlt h').ne
    · exact h'
    · exact absurd h0 (hlt h').ne'
  have hsc : scale s = scale t := by rw [scale, hs, scale]
  rw [hsc] at h2
  exact exists_turns (mul_right_cancel₀ (factor_pos hu t).ne' h2) hs

/-- During the motion the second circle does not meet the first. -/
theorem round_ne {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s t : ℝ) :
    !₂[Real.cos s, Real.sin s, 0] ≠ round u t := by
  intro h
  have h0 : Real.cos s = (1 - u) * scale t + u * (1 + Real.sin t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : 0 = Real.cos t * ((1 - u) * scale t + u) := congrFun (congrArg WithLp.ofLp h) 2
  have hc : Real.cos t = 0 := (mul_eq_zero.1 h2.symm).resolve_right (factor_pos hu t).ne'
  have hs : Real.cos s ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq s
    rw [h1] at this
    linarith
  have ht : Real.sin t ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hc] at this
    linarith
  have hr : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsc : scale t * (√2 - Real.sin t) = 1 := inv_mul_cancel₀ (sub_sin_pos t).ne'
  have hpos := scale_pos t
  rcases sq_eq_one_iff.1 ht with h' | h'
  · rw [h'] at hsc h0
    have h3 : 2 ≤ scale t := by nlinarith
    have h4 : (2 : ℝ) ≤ Real.cos s := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hu.2)]
    linarith [Real.cos_le_one s]
  · rw [h'] at hsc h0
    have h3 : scale t < 1 := by nlinarith
    have h4 : 0 ≤ Real.cos s := by
      rw [h0]
      nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hpos.le]
    have h5 : Real.cos s < 1 := by
      rw [h0]
      nlinarith [mul_nonneg hu.1 hpos.le]
    nlinarith

/-- During the motion the curves have period `2π`. -/
theorem periodic_motion (u : ℝ) (i : Fin 2) : Function.Periodic (motion u i) (2 * Real.pi) := by
  intro t
  have h : t + 2 * Real.pi + u * (Real.pi / 2) = t + u * (Real.pi / 2) + 2 * Real.pi := by ring
  fin_cases i
  · simp [motion]
  · simp [motion, round, scale, h]

/-- During the motion the velocities do not vanish. -/
theorem deriv_motion_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    deriv (motion u i) t ≠ 0 := by
  fin_cases i
  · have e : motion u 0 = hopfCurve 0 := by
      funext t
      simp [motion, hopfCurve]
    change deriv (motion u 0) t ≠ 0
    rw [e]
    exact deriv_hopfCurve_ne_zero 0 t
  · have e : motion u 1 = fun t => round u (t + u * (Real.pi / 2)) := by
      funext t
      simp [motion]
    change deriv (motion u 1) t ≠ 0
    rw [e, deriv_comp_add_const]
    exact deriv_round_ne_zero hu _

/-- During the motion the two curves are simple and disjoint. -/
theorem motion_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : motion u i s = motion u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i <;> fin_cases j
  · have h' : !₂[Real.cos s, Real.sin s, 0] = !₂[Real.cos t, Real.sin t, 0] := h
    exact ⟨rfl, exists_turns (congrFun (congrArg WithLp.ofLp h') 0)
      (congrFun (congrArg WithLp.ofLp h') 1)⟩
  · exact absurd h (round_ne hu s _)
  · exact absurd h.symm (round_ne hu t _)
  · obtain ⟨k, hk⟩ := round_injective hu h
    exact ⟨rfl, k, by linarith⟩

/-- The unit circle and the meridian circle, in coordinates. -/
theorem linkedPair_eq (i : Fin 2) (t : ℝ) :
    Canon.UnknotTube.linkedPair (i == 1) (Circle.exp t, 0) = motion 0 i t := by
  fin_cases i
  · change Canon.UnknotTube.tube (Circle.exp t, 0) = _
    ext k
    fin_cases k <;> simp [motion, Canon.UnknotTube.tube, Canon.UnknotTube.tubeMap,
      Canon.UnknotTube.den, Canon.UnknotTube.point, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · change Canon.UnknotTube.tube (1, (Circle.exp t : ℂ)) = _
    have h : Canon.UnknotTube.den (Circle.exp t : ℂ) = √2 - Real.sin t := by
      rw [Canon.UnknotTube.den, Circle.norm_coe, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      norm_num
    have h' : Canon.UnknotTube.tube (1, (Circle.exp t : ℂ)) =
        scale t • Canon.UnknotTube.point 1 (Real.cos t) := by
      simp only [Canon.UnknotTube.tube, Canon.UnknotTube.tubeMap, h, scale, Circle.coe_one]
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [h']
    ext k
    fin_cases k <;> simp [motion, round, Canon.UnknotTube.point, mul_comm]

/-- The pair of circles, as a link: the unit circle of the plane, and a meridian circle of its
tube. -/
def pairLink : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i t => Canon.UnknotTube.linkedPair (i == 1) (Circle.exp t, 0))
    (fun i => by
      simp only [linkedPair_eq]
      exact contDiff_motion_curve 0 i)
    (fun i => by
      simp only [linkedPair_eq]
      exact periodic_motion 0 i)
    (fun i => by
      simp only [linkedPair_eq]
      exact deriv_motion_ne_zero ⟨le_rfl, zero_le_one⟩ i)
    (fun i j s t => by
      simp only [linkedPair_eq]
      exact motion_injective ⟨le_rfl, zero_le_one⟩ i j s t)

/-- The components of the link of the pair of circles. -/
theorem pairLink_apply (i : Fin 2) (t : ℝ) :
    pairLink i t = Canon.UnknotTube.linkedPair (i == 1) (Circle.exp t, 0) := rfl

/-- The unit circle with its meridian circle is the Hopf link with the second circle reversed. -/
theorem isotopicB_hopfLink : pairLink.IsotopicB (hopfLink.reorient ![false, true]) := by
  refine Link.isotopic_of_curveFamily _ _ motion contDiff_motion (fun u _ => periodic_motion u)
    (fun u hu => deriv_motion_ne_zero hu) (fun u hu => motion_injective hu)
    (fun i t => (linkedPair_eq i t).symm) fun i t => ?_
  fin_cases i
  · change _ = hopfCurve 0 t
    simp [motion, hopfCurve]
  · change _ = hopfCurve 1 (-t)
    simp [motion, round, hopfCurve, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- Without orientations, the unit circle with its meridian circle is the Hopf link. -/
theorem unorientedEquivalent_hopfLink : pairLink.UnorientedEquivalent hopfLink :=
  isotopicB_hopfLink.equivalent.unorientedEquivalent.trans
    (Link.unorientedEquivalent_reorient hopfLink _).symm

end Published2.Links.HopfPair
