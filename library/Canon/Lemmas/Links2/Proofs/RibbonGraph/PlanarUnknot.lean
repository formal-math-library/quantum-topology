/-
A framed circle with the extremes of a drawn one is a framed unknot.
-/
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Published3.Knot.FramedUnknot

/-!
# Framed circles drawn by a minimum and a maximum

The circle that a minimum and a maximum draw in the plane `y = 0` is not round, but its height
determines the sine of the parameter and its first coordinate the cosine.  So it is moved to the
round circle of the plane `z = 0` along straight segments, and a field that makes `m` turns about it
is carried along.

## Main result

* `Published2.Links.RibbonGraph.isotopicB_framedUnknot_of_drawn`: such a framed knot is isotopic to
  `Published3.framedUnknot (-m)`.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The first coordinate of the drawn circle. -/
private def width (t : ℝ) : ℝ := smoothTransition ((1 - cos t) / 2)

/-- The speed of the first coordinate of the drawn circle. -/
private def speed (t : ℝ) : ℝ := deriv width t

private theorem contDiff_width : ContDiff ℝ ∞ width :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_cos).div_const _)

private theorem hasDerivAt_width (t : ℝ) : HasDerivAt width (speed t) t :=
  (contDiff_width.differentiable (by simp) t).hasDerivAt

private theorem contDiff_speed : ContDiff ℝ ∞ speed := (contDiff_infty_iff_deriv.1 contDiff_width).2

private theorem speed_of_cos_eq_zero {t : ℝ} (h : cos t = 0) : speed t = sin t := by
  have h1 : HasDerivAt (fun u : ℝ => (1 - cos u) / 2) (sin t / 2) t := by
    simpa using ((hasDerivAt_cos t).const_sub 1).div_const 2
  have h2 : HasDerivAt smoothTransition 2 ((1 - cos t) / 2) := by
    rw [h, sub_zero]
    exact Canon.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt width (2 * (sin t / 2)) t := h2.comp t h1
  rw [speed, h3.deriv]
  ring

private theorem speed_add_two_pi (t : ℝ) : speed (t + 2 * π) = speed t := by
  rw [speed, ← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext fun u => by simp [width])

private theorem width_lt {s t : ℝ} (h : cos t < cos s) : width s < width t :=
  Canon.smoothTransition_strictMonoOn
    ⟨by linarith [cos_le_one s], by linarith [neg_one_le_cos s]⟩
    ⟨by linarith [cos_le_one t], by linarith [neg_one_le_cos t]⟩ (by linarith)

/-- The curves between the drawn circle (`u = 0`) and the round one (`u = 1`). -/
private def middle (ε u t : ℝ) : Space :=
  !₂[(1 - u) * (1 + width t) - u * cos t, -u * sin t, (1 - u) * (1 + ε * sin t / 4)]

/-- The velocity of the first coordinate of the curves between the circles. -/
private def pace (u t : ℝ) : ℝ := (1 - u) * speed t + u * sin t

/-- The fields between the field of the drawn circle (`u = 0`) and that of the round one (`u = 1`),
at the angle `φ` from the plane of the curve. -/
private def field (ε u φ t : ℝ) : Space :=
  !₂[-((4 - 3 * u) * cos φ * (u ^ 2 + (1 - u) ^ 2 / 16) * cos t),
    -((4 - 3 * u) * cos φ * u * pace u t) + sin φ * ε * (1 - u),
    (4 - 3 * u) * cos φ * (ε * (1 - u) / 4) * pace u t + sin φ * u]

private theorem hasDerivAt_middle (ε u t : ℝ) :
    HasDerivAt (middle ε u) !₂[pace u t, -u * cos t, (1 - u) * (ε * cos t / 4)] t := by
  have h : HasDerivAt (fun t => ![(1 - u) * (1 + width t) - u * cos t, -u * sin t,
      (1 - u) * (1 + ε * sin t / 4)]) ![pace u t, -u * cos t, (1 - u) * (ε * cos t / 4)] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine ((((hasDerivAt_width t).const_add 1).const_mul (1 - u)).sub
        ((hasDerivAt_cos t).const_mul u)).congr_deriv ?_
      simp [pace]
    · exact (hasDerivAt_sin t).const_mul (-u)
    · exact ((((hasDerivAt_sin t).const_mul ε).div_const 4).const_add 1).const_mul (1 - u)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private theorem pace_ne_zero {u t : ℝ} (h : cos t = 0) : pace u t ≠ 0 := by
  intro h0
  have h1 : sin t = 0 := by
    rw [pace, speed_of_cos_eq_zero h] at h0
    linarith
  simpa [h, h1] using sin_sq_add_cos_sq t

private theorem size_pos (u : ℝ) : 0 < u ^ 2 + (1 - u) ^ 2 / 16 := by
  nlinarith [sq_nonneg (17 * u - 1)]

private theorem field_ne {ε u : ℝ} (hε : ε ^ 2 = 1) (hu : u ∈ Icc (0 : ℝ) 1) (φ t c : ℝ) :
    field ε u φ t ≠ c • deriv (middle ε u) t := by
  intro h
  rw [(hasDerivAt_middle ε u t).deriv] at h
  have h0 : -((4 - 3 * u) * cos φ * (u ^ 2 + (1 - u) ^ 2 / 16) * cos t) = c * pace u t := by
    simpa [field] using congrArg (fun v : Space => v 0) h
  have h1 : -((4 - 3 * u) * cos φ * u * pace u t) + sin φ * ε * (1 - u) = c * (-u * cos t) := by
    simpa [field] using congrArg (fun v : Space => v 1) h
  have h2 : (4 - 3 * u) * cos φ * (ε * (1 - u) / 4) * pace u t + sin φ * u =
      c * ((1 - u) * (ε * cos t / 4)) := by
    simpa [field] using congrArg (fun v : Space => v 2) h
  have hs : sin φ = 0 := by
    have h3 : sin φ * (u ^ 2 + (1 - u) ^ 2 / 4) = 0 := by
      linear_combination (ε * (1 - u) / 4) * h1 + u * h2 - sin φ * (1 - u) ^ 2 / 4 * hε
    refine (mul_eq_zero.1 h3).resolve_right ?_
    nlinarith [size_pos u, sq_nonneg (1 - u)]
  have hA : (4 - 3 * u) * cos φ ≠ 0 := by
    refine mul_ne_zero (by linarith [hu.2]) fun hc => ?_
    simpa [hs, hc] using sin_sq_add_cos_sq φ
  have h3 : (4 - 3 * u) * cos φ * pace u t = c * cos t := by
    rw [hs] at h1 h2
    linear_combination -h1 + 4 * ε * h2 - ((4 - 3 * u) * cos φ * (1 - u) * pace u t -
      c * (1 - u) * cos t) * hε
  have h4 : (4 - 3 * u) * cos φ * ((u ^ 2 + (1 - u) ^ 2 / 16) * cos t ^ 2 + pace u t ^ 2) = 0 := by
    linear_combination -cos t * h0 + pace u t * h3
  have h5 := (mul_eq_zero.1 h4).resolve_left hA
  have h6 : 0 ≤ (u ^ 2 + (1 - u) ^ 2 / 16) * cos t ^ 2 :=
    mul_nonneg (size_pos u).le (sq_nonneg _)
  have h7 : cos t = 0 := by
    have : (u ^ 2 + (1 - u) ^ 2 / 16) * cos t ^ 2 = 0 := by nlinarith [sq_nonneg (pace u t)]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (size_pos u).ne')
  exact pace_ne_zero h7 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith))

private theorem middle_injective {ε u : ℝ} (hε : ε ^ 2 = 1) (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : middle ε u s = middle ε u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : (1 - u) * (1 + width s) - u * cos s = (1 - u) * (1 + width t) - u * cos t := by
    simpa [middle] using congrArg (fun v : Space => v 0) h
  have h1 : u * sin s = u * sin t := by
    simpa [middle] using congrArg (fun v : Space => v 1) h
  have h2 : (1 - u) * (1 + ε * sin s / 4) = (1 - u) * (1 + ε * sin t / 4) := by
    simpa [middle] using congrArg (fun v : Space => v 2) h
  have hsin : sin s = sin t := by
    linear_combination h1 + 4 * ε * h2 - (1 - u) * (sin s - sin t) * hε
  have key : ∀ a b : ℝ, cos a < cos b →
      (1 - u) * (1 + width b) - u * cos b < (1 - u) * (1 + width a) - u * cos a := fun a b hab => by
    have hw := width_lt hab
    rcases eq_or_lt_of_le hu.1 with h3 | h3
    · rw [← h3]
      linarith
    · nlinarith [mul_pos h3 (sub_pos.2 hab), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hw).le]
  have hcos : cos s = cos t := by
    rcases lt_trichotomy (cos s) (cos t) with h3 | h3 | h3
    · exact absurd h0 (key s t h3).ne'
    · exact h3
    · exact absurd h0 (key t s h3).ne
  have := Real.Angle.cos_sin_inj hcos hsin
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by rw [hk, mul_comm]⟩

/-- The family of curves, its parameters moved so that it ends with the parameters of the round
circle. -/
private def curves (ε u : ℝ) (_ : Fin 1) (t : ℝ) : Space := middle ε u (t - π * u)

/-- The family of fields. -/
private def fields (ε : ℝ) (m : ℤ) (u : ℝ) (_ : Fin 1) (t : ℝ) : Space :=
  field ε u (m * (t - π * u) + (m * π * u - (1 - u) * (ε * (π / 2)))) (t - π * u)

private theorem contDiff_moved : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - π * p.1 :=
  contDiff_snd.sub (contDiff_const.mul contDiff_fst)

private theorem contDiff_curves (ε : ℝ) (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => curves ε p.1 i p.2 := by
  have hw := contDiff_width.comp contDiff_moved
  have hc := contDiff_cos.comp contDiff_moved
  have hs := contDiff_sin.comp contDiff_moved
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact ((contDiff_const.sub hu).mul (contDiff_const.add hw)).sub (hu.mul hc)
  · exact hu.neg.mul hs
  · exact (contDiff_const.sub hu).mul (contDiff_const.add ((contDiff_const.mul hs).div_const 4))

private theorem contDiff_fields (ε : ℝ) (m : ℤ) (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => fields ε m p.1 i p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (m : ℝ) * (p.2 - π * p.1) +
      (m * π * p.1 - (1 - p.1) * (ε * (π / 2))) :=
    (contDiff_const.mul contDiff_moved).add ((contDiff_const.mul hu).sub
      ((contDiff_const.sub hu).mul contDiff_const))
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => pace p.1 (p.2 - π * p.1) :=
    ((contDiff_const.sub hu).mul (contDiff_speed.comp contDiff_moved)).add
      (hu.mul (contDiff_sin.comp contDiff_moved))
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (4 - 3 * p.1) * cos ((m : ℝ) * (p.2 - π * p.1) +
      (m * π * p.1 - (1 - p.1) * (ε * (π / 2)))) :=
    (contDiff_const.sub (contDiff_const.mul hu)).mul (contDiff_cos.comp hφ)
  have hS := contDiff_sin.comp hφ
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact ((hA.mul ((hu.pow 2).add (((contDiff_const.sub hu).pow 2).div_const 16))).mul
      (contDiff_cos.comp contDiff_moved)).neg
  · exact ((hA.mul hu).mul hp).neg.add ((hS.mul contDiff_const).mul (contDiff_const.sub hu))
  · exact ((hA.mul ((contDiff_const.mul (contDiff_const.sub hu)).div_const 4)).mul hp).add
      (hS.mul hu)

private theorem deriv_curves (ε u : ℝ) (i : Fin 1) (t : ℝ) :
    deriv (curves ε u i) t = deriv (middle ε u) (t - π * u) :=
  deriv_comp_sub_const (f := middle ε u) (a := π * u) t

private theorem deriv_middle_ne_zero {ε u : ℝ} (hε : ε ^ 2 = 1) (t : ℝ) :
    deriv (middle ε u) t ≠ 0 := by
  intro h
  rw [(hasDerivAt_middle ε u t).deriv] at h
  have h0 : pace u t = 0 := by simpa using congrArg (fun v : Space => v 0) h
  have h1 : -(u * cos t) = 0 := by simpa using congrArg (fun v : Space => v 1) h
  have h2 : (1 - u) * (ε * cos t / 4) = 0 := congrArg (fun v : Space => v 2) h
  refine pace_ne_zero (u := u) (t := t) ?_ h0
  linear_combination -h1 + 4 * ε * h2 - (1 - u) * cos t * hε

private theorem middle_add_two_pi (ε u t : ℝ) : middle ε u (t + 2 * π) = middle ε u t := by
  simp [middle, width]

private theorem field_add_two_pi (ε u φ t : ℝ) : field ε u φ (t + 2 * π) = field ε u φ t := by
  simp [field, pace, speed_add_two_pi]

private theorem field_angle (ε u φ t : ℝ) (m : ℤ) :
    field ε u (φ + m * (2 * π)) t = field ε u φ t := by
  simp [field, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

private theorem periodic_fields (ε : ℝ) (m : ℤ) (u : ℝ) (i : Fin 1) :
    Function.Periodic (fields ε m u i) (2 * π) := fun t => by
  have h : (m : ℝ) * (t + 2 * π - π * u) + (m * π * u - (1 - u) * (ε * (π / 2))) =
      m * (t - π * u) + (m * π * u - (1 - u) * (ε * (π / 2))) + m * (2 * π) := by ring
  rw [fields, h, field_angle, show t + 2 * π - π * u = t - π * u + 2 * π by ring, field_add_two_pi]
  rfl

/-- The positive combinations of two vectors that complete velocity and band to positive frames are
not tangent, in coordinates. -/
private theorem false_of_combination {a e s k r x y z u c : ℝ} (hr : 0 < r)
    (hsk : s ^ 2 + k ^ 2 = 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : 0 < a * (s * z - r * k * a * y) + e * (-(r * k * e * y) - s * x))
    (h0 : (1 - u) * x - u * (s * e) = c * a) (h1 : (1 - u) * y + -(u * k) = 0)
    (h2 : (1 - u) * z + u * (s * a) = c * e) : False := by
  have key : (1 - u) * (a * (s * z - r * k * a * y) + e * (-(r * k * e * y) - s * x)) +
      u * ((a ^ 2 + e ^ 2) * (s ^ 2 + r * k ^ 2)) = 0 := by
    linear_combination a * s * h2 - r * k * (a ^ 2 + e ^ 2) * h1 - e * s * h0
  have hae : 0 < a ^ 2 + e ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h3 => ?_
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg a, sq_nonneg e]
    simp [ha, he] at h
  have hsr : 0 < s ^ 2 + r * k ^ 2 := by
    rcases eq_or_ne k 0 with hk | hk
    · rw [hk] at hsk ⊢
      linarith
    · positivity
  have hp := mul_pos hae hsr
  rcases eq_or_lt_of_le hu.2 with h3 | h3
  · rw [h3] at key
    linarith
  · nlinarith [mul_pos (sub_pos.2 h3) h, mul_nonneg hu.1 hp.le]

open Knot (coords3)
open Canon (planeFraming)
open Published3 (framedUnknot turningField)
open RibbonGraphB (det3)

/-- **The drawn circle.**  Let `N` be a framed knot whose curve is the circle that a minimum and a
maximum draw in the plane `y = 0`, run in one direction or the other, and let a band along it make
`m` turns, for an integer `m`: at the parameter `t` it is at the angle `m t` from that plane.  If
velocity, band and field make positive frames, then `N` is isotopic to the unknot with framing `-m`.
-/
theorem isotopicB_framedUnknot_of_drawn {N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ}
    (hε : ε ^ 2 = 1) (m : ℤ) {r : ℝ} (hr : 0 < r)
    (hN : ∀ t, N.toFun 0 t = !₂[1 + smoothTransition ((1 - cos t) / 2), 0, 1 + ε * sin t / 4])
    (hf : ∀ t, 0 < det3 (coords3 (deriv (N.toFun 0) t))
      (coords3 ((r * cos (m * t)) • planeFraming (deriv (N.toFun 0) t) +
        sin (m * t) • !₂[(0 : ℝ), 1, 0])) (coords3 (N.framing 0 t))) :
    N.IsotopicB (framedUnknot (-m)) := by
  have hc : N.toFun 0 = middle ε 0 := funext fun t => (hN t).trans (by simp [middle, width])
  have hd : ∀ t, deriv (N.toFun 0) t = !₂[speed t, 0, ε * cos t / 4] := fun t => by
    rw [hc, (hasDerivAt_middle ε 0 t).deriv]
    simp [pace]
  let K : Knot.FramedLink Space 1 := Knot.FramedLink.withFraming N.toLink (fields ε m 0)
    (fun i => (contDiff_fields ε m i).comp (contDiff_const.prodMk contDiff_id))
    (periodic_fields ε m 0) fun i t c => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show fields ε m 0 0 t ≠ c • deriv (N.toFun 0) t
      rw [hc, fields, mul_zero, sub_zero]
      exact field_ne hε ⟨le_rfl, zero_le_one⟩ _ _ _
  have hK : ∀ t, K.framing 0 t = !₂[-(ε * sin (m * t) * cos t / 4), -cos (m * t),
      sin (m * t) * speed t] := fun t => by
    have he : ε = 1 ∨ ε = -1 := mul_self_eq_one_iff.1 ((sq ε).symm.trans hε)
    have h1 : cos (m * t - ε * (π / 2)) = ε * sin (m * t) := by
      rcases he with rfl | rfl <;> simp [cos_sub, cos_add]
    have h2 : sin (m * t - ε * (π / 2)) = -(ε * cos (m * t)) := by
      rcases he with rfl | rfl <;> simp [sin_sub, sin_add]
    have h3 : (m : ℝ) * (t - π * 0) + (m * π * 0 - (1 - 0) * (ε * (π / 2))) =
        m * t - ε * (π / 2) := by ring
    show fields ε m 0 0 t = _
    rw [fields, h3, field, h1, h2]
    ext i
    fin_cases i
    · simp
      ring
    · simp
      linear_combination cos (m * t) * hε
    · simp [pace]
      left
      linear_combination sin (m * t) * hε
  refine (Knot.FramedLink.isotopic_of_framing_segment N K (fun _ _ => rfl) ?_).trans
    (Knot.FramedLink.isotopic_of_family K (framedUnknot (-m)) (curves ε) (fields ε m)
      (contDiff_curves ε) (contDiff_fields ε m) ?_ ?_ ?_ (fun u _ => periodic_fields ε m u) ?_ ?_
      (fun _ _ => rfl) ?_ ?_)
  · intro u hu i t c h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hK, hd] at h
    have h0 := hf t
    rw [hd] at h0
    have e0 := congrArg (fun v : Space => v 0) h
    have e1 := congrArg (fun v : Space => v 1) h
    have e2 := congrArg (fun v : Space => v 2) h
    simp [planeFraming, det3, Knot.coords3_apply] at h0 e0 e1 e2
    exact false_of_combination hr (sin_sq_add_cos_sq (m * t)) hu h0 (by linarith) e1 e2
  · intro u _ i t
    show middle ε u (t + 2 * π - π * u) = _
    rw [show t + 2 * π - π * u = t - π * u + 2 * π by ring, middle_add_two_pi]
    rfl
  · intro u _ i t
    rw [deriv_curves]
    exact deriv_middle_ne_zero hε _
  · intro u hu i j s t h
    obtain ⟨k, hk⟩ := middle_injective hε hu h
    exact ⟨Subsingleton.elim i j, k, by linarith⟩
  · intro u hu i t c
    rw [deriv_curves]
    exact field_ne hε hu _ _ _
  · intro i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show middle ε 0 (t - π * 0) = N.toFun 0 t
    rw [hc, mul_zero, sub_zero]
  · intro i t
    show middle ε 1 (t - π * 1) = Knot.unknotCurve t
    simp [middle, Knot.unknotCurve]
  · intro i t
    have h3 : (m : ℝ) * (t - π * 1) + (m * π * 1 - (1 - 1) * (ε * (π / 2))) = m * t := by ring
    show fields ε m 1 i t = _
    rw [fields, h3]
    simp [field, framedUnknot, turningField, pace, show (4 : ℝ) - 3 = 1 by norm_num]

end Published2.Links.RibbonGraph

end
