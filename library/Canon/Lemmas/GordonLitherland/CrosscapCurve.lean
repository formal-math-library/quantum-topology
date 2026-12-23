/-
The edge of the model crosscap is an unknotted kink.
-/
import Canon.Lemmas.GordonLitherland.CrosscapSurface

/-!
# The edge of the model crosscap

The edge of the model crosscap is a smooth embedded arc.  Its projection to the plane has one
double point; making the height increase along it, then straightening the projection and then
dropping the height deforms it, through embedded arcs fixed outside a ball, to the edge line.

## Main definitions

* `Knot.GordonLitherland.Crosscap.kink`: the edge of the model crosscap.
* `Knot.GordonLitherland.Crosscap.IsModelArc`: an arc that is the edge line outside a ball.

## Main results

* `Knot.GordonLitherland.Crosscap.range_kink`, `Knot.GordonLitherland.Crosscap.isModelArc_kink`.
* `Knot.GordonLitherland.Crosscap.isModelArc_raiseKink`,
  `Knot.GordonLitherland.Crosscap.isModelArc_flattenKink`,
  `Knot.GordonLitherland.Crosscap.isModelArc_dropKink`: the three stages of the deformation.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.Crosscap

/-- An arc of the model that is the edge line outside a ball and is smoothly embedded. -/
structure IsModelArc (γ : ℝ → E3) : Prop where
  /-- The arc is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- The arc is the edge line for large parameters. -/
  eq_line : ∀ t, 8 ≤ |t| → γ t = vec 0 (-2) t
  /-- The rest of the arc lies in a ball. -/
  norm_lt : ∀ t, |t| ≤ 8 → ‖γ t‖ < 15
  /-- The arc has no double point. -/
  injective : Function.Injective γ
  /-- The arc has no stationary point. -/
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0

/-- The angle along the kink: it goes down by one and a half turns. -/
def turn (t : ℝ) : ℝ := -arctan (t / 2) - π * (2 * smoothTransition (4 * t + 1 / 2) - 1)

/-- The edge of the model crosscap. -/
def kink (t : ℝ) : E3 := if |t| ≤ 3 / 10 then bandPt (turn t) (-1 / 2) else vec 0 (-2) t

/-- The distance from the axis along the kink. -/
def kinkRadius (t : ℝ) : ℝ :=
  if |t| ≤ 3 / 10 then planeRadius (turn t) (-1 / 2) else √(4 + t ^ 2)

/-- The height along the kink. -/
def kinkHeight (t : ℝ) : ℝ := if |t| ≤ 3 / 10 then -1 / 2 * sin (twist (turn t)) else 0

/-- An increasing height, constant zero far away. -/
def ramp (t : ℝ) : ℝ := t * smoothTransition (7 - t) * smoothTransition (7 + t)

/-- The angle along the kink is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (contDiff_arctan.comp (contDiff_id.div_const _)).neg.sub (contDiff_const.mul
    ((contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const))

/-- The angle along the kink decreases. -/
theorem strictAnti_turn : StrictAnti turn := fun a b h => by
  have h1 := arctan_strictMono (div_lt_div_of_pos_right h two_pos)
  have h2 := smoothTransition.monotone (show 4 * a + 1 / 2 ≤ 4 * b + 1 / 2 by linarith)
  have := mul_le_mul_of_nonneg_left h2 pi_pos.le
  unfold turn; linarith

/-- The angle along the kink stays within one and a half turns. -/
theorem abs_turn_lt (t : ℝ) : |turn t| < 3 * π / 2 := by
  obtain ⟨h1, h2⟩ := arctan_mem_Ioo (t / 2)
  have h3 := smoothTransition.nonneg (4 * t + 1 / 2)
  have h4 := smoothTransition.le_one (4 * t + 1 / 2)
  rw [abs_lt]
  constructor <;> unfold turn <;> nlinarith [pi_pos]

/-- The angle before the kink. -/
theorem turn_of_le {t : ℝ} (h : t ≤ -(1 / 8)) : turn t = π - arctan (t / 2) := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- The angle after the kink. -/
theorem turn_of_ge {t : ℝ} (h : 1 / 8 ≤ t) : turn t = π - arctan (t / 2) + (-1 : ℤ) * (2 * π) := by
  rw [turn, smoothTransition.one_of_one_le (by linarith)]; push_cast; ring

/-- The velocity of the angle is negative. -/
theorem deriv_turn_ne_zero (t : ℝ) : deriv turn t ≠ 0 := by
  have h1 : HasDerivAt (fun s => arctan (s / 2)) (1 / (1 + (t / 2) ^ 2) * (1 / 2)) t :=
    HasDerivAt.arctan ((hasDerivAt_id t).div_const 2)
  have hd : HasDerivAt (fun s => smoothTransition (4 * s + 1 / 2))
      (deriv (fun s => smoothTransition (4 * s + 1 / 2)) t) t :=
    ((smoothTransition.contDiff (n := 1)).comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)).differentiable one_ne_zero t |>.hasDerivAt
  have hnn : 0 ≤ deriv (fun s => smoothTransition (4 * s + 1 / 2)) t :=
    Monotone.deriv_nonneg fun a b h => smoothTransition.monotone (by linarith)
  have h := h1.fun_neg.fun_sub (((hd.const_mul 2).sub_const 1).const_mul π)
  rw [show turn = fun s => -arctan (s / 2) - π * (2 * smoothTransition (4 * s + 1 / 2) - 1) from
    rfl, h.deriv]
  have : 0 < 1 / (1 + (t / 2) ^ 2) * (1 / 2) := by positivity
  nlinarith [pi_pos]

/-- A band point a few turns away. -/
theorem bandPt_add_int_mul (θ a : ℝ) (k : ℤ) :
    bandPt (θ + k * (2 * π)) a = bandPt θ ((-1) ^ k * a) := by
  simp only [bandPt, planeRadius, twist_add_int_mul, cos_add_int_mul_pi, sin_add_int_mul_pi,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, holeRadius]
  congr 1 <;> ring

/-- Near the two ends of the band the kink is the edge line. -/
theorem bandPt_turn {t : ℝ} (h1 : 1 / 4 ≤ |t|) (h2 : |t| ≤ 2 / 5) :
    bandPt (turn t) (-1 / 2) = vec 0 (-2) t := by
  have hq : |t / 2| ≤ 1 / 4 := by rw [abs_div, abs_two]; linarith
  rcases le_abs.1 h1 with h | h
  · rw [turn_of_ge (by linarith), bandPt_add_int_mul, bandPt_neck hq,
      neckTwist_of_ge (by linarith), sin_zero, cos_zero]
    congr 1 <;> norm_num
    ring
  · rw [turn_of_le (by linarith), bandPt_neck hq, neckTwist_of_le (by linarith), sin_pi, cos_pi]
    congr 1 <;> norm_num
    ring

/-- Up to `2 / 5` the kink runs along the band. -/
theorem kink_eq_bandPt {t : ℝ} (h : |t| ≤ 2 / 5) : kink t = bandPt (turn t) (-1 / 2) := by
  rw [kink]
  split_ifs with h'
  · rfl
  · exact (bandPt_turn (by push Not at h'; linarith) h).symm

/-- From `1 / 4` on the kink is the edge line. -/
theorem kink_eq_line {t : ℝ} (h : 1 / 4 ≤ |t|) : kink t = vec 0 (-2) t := by
  rw [kink]
  split_ifs with h'
  · exact bandPt_turn h (by linarith)
  · rfl

/-- The kink in polar coordinates. -/
theorem kink_eq_polar (t : ℝ) :
    kink t = vec (kinkHeight t) (kinkRadius t * cos (turn t)) (kinkRadius t * sin (turn t)) := by
  rw [kink, kinkHeight, kinkRadius]
  split_ifs with h
  · rfl
  · push Not at h
    have hs : √(4 + t ^ 2) = 2 * √(1 + (t / 2) ^ 2) := by
      rw [show (4 : ℝ) + t ^ 2 = 2 ^ 2 * (1 + (t / 2) ^ 2) by ring, sqrt_mul (by norm_num),
        sqrt_sq (by norm_num)]
    have hs0 : √(1 + (t / 2) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have e : cos (turn t) = -(1 / √(1 + (t / 2) ^ 2)) ∧
        sin (turn t) = t / 2 / √(1 + (t / 2) ^ 2) := by
      rcases lt_abs.1 h with h' | h'
      · rw [turn_of_ge (by linarith), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
          cos_pi_sub_arctan, sin_pi_sub_arctan]
        exact ⟨rfl, rfl⟩
      · rw [turn_of_le (by linarith), cos_pi_sub_arctan, sin_pi_sub_arctan]
        exact ⟨rfl, rfl⟩
    rw [e.1, e.2, hs]
    congr 1 <;> field_simp

/-- The distance from the axis is positive. -/
theorem kinkRadius_pos (t : ℝ) : 0 < kinkRadius t := by
  rw [kinkRadius]
  split_ifs
  · exact lt_of_lt_of_le one_pos (planeRadius_bounds (by norm_num [abs_le])).1
  · positivity

/-- The kink is smooth. -/
theorem contDiff_kink : ContDiff ℝ ∞ kink := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge |t| (2 / 5) with h | h
  · refine ((contDiff_bandPt (-1 / 2)).comp contDiff_turn).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds h)] with s hs
    exact kink_eq_bandPt hs.le
  · refine (contDiff_vec contDiff_const contDiff_const contDiff_id).contDiffAt.congr_of_eventuallyEq
      (f := fun s : ℝ => vec 0 (-2) s) ?_
    filter_upwards [continuous_abs.continuousAt.eventually
      (eventually_gt_nhds (show (1 : ℝ) / 4 < |t| by linarith))] with s hs
    exact kink_eq_line hs.le

/-- Two points of the kink over one point of the plane are the two points of the crossing, in
this order of height. -/
theorem kinkHeight_lt_of_plane_eq {s t : ℝ} (hst : s < t) (h1 : kink s 1 = kink t 1)
    (h2 : kink s 2 = kink t 2) :
    |s| ≤ 3 / 10 ∧ |t| ≤ 3 / 10 ∧ kinkHeight s < kinkHeight t := by
  simp only [kink_eq_polar, vec_one, vec_two] at h1 h2
  have hr : kinkRadius s = kinkRadius t := by
    have e : kinkRadius s ^ 2 = kinkRadius t ^ 2 := by
      linear_combination (kinkRadius s * cos (turn s) + kinkRadius t * cos (turn t)) * h1 +
        (kinkRadius s * sin (turn s) + kinkRadius t * sin (turn t)) * h2 -
        kinkRadius s ^ 2 * sin_sq_add_cos_sq (turn s) +
        kinkRadius t ^ 2 * sin_sq_add_cos_sq (turn t)
    nlinarith [kinkRadius_pos s, kinkRadius_pos t]
  rw [← hr] at h1 h2
  have hang := Real.Angle.cos_sin_inj (θ := turn s) (ψ := turn t)
    (mul_left_cancel₀ (kinkRadius_pos s).ne' h1) (mul_left_cancel₀ (kinkRadius_pos s).ne' h2)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hlt := strictAnti_turn hst
  obtain ⟨hs1, hs2⟩ := abs_lt.1 (abs_turn_lt s)
  obtain ⟨ht1, ht2⟩ := abs_lt.1 (abs_turn_lt t)
  have hk1 : k = 1 := by
    have a1 : (0 : ℝ) < k := by nlinarith [pi_pos]
    have a2 : (k : ℝ) < 2 := by nlinarith [pi_pos]
    have : 0 < k := by exact_mod_cast a1
    have : k < 2 := by exact_mod_cast a2
    omega
  rw [hk1, Int.cast_one, mul_one] at hk
  -- the radius is small next to the hole, so both parameters are on the band
  have big : ∀ x : ℝ, 2 ≤ √(4 + x ^ 2) := fun x =>
    (le_sqrt zero_le_two (by positivity)).2 (by nlinarith [sq_nonneg x])
  have small : ∀ θ : ℝ, |θ| ≤ π - 1 / 16 → planeRadius θ (-1 / 2) ≤ 5 / 4 := fun θ hθ => by
    rw [planeRadius, twist_eq_zero hθ, cos_zero]
    linarith [(holeRadius_bounds θ).2.1]
  have hs8 : s < 1 / 8 := by
    by_contra h
    push Not at h
    have e := turn_of_ge h
    push_cast at e
    linarith [(arctan_mem_Ioo (s / 2)).1, pi_pos]
  have ht8 : -(1 / 8) < t := by
    by_contra h
    push Not at h
    have e := turn_of_le h
    linarith [(arctan_mem_Ioo (t / 2)).2, pi_pos]
  rw [kinkRadius, kinkRadius] at hr
  have hin : |s| ≤ 3 / 10 ∧ |t| ≤ 3 / 10 := by
    have hs0 : -(3 / 10) ≤ s := by
      by_contra h
      push Not at h
      have es := turn_of_le (t := s) (by linarith)
      have hlo := le_arctan_of_le (q := -(s / 2)) (by linarith)
      rw [arctan_neg] at hlo
      rw [if_neg (fun h' => by linarith [(abs_le.1 h').1])] at hr
      split_ifs at hr with ht
      · linarith [big s, small (turn t) (abs_le.2 ⟨by linarith,
          by linarith [(arctan_mem_Ioo (s / 2)).1, pi_gt_three]⟩)]
      · push Not at ht
        have et := turn_of_ge (t := t) (by rcases lt_abs.1 ht with h' | h' <;> linarith)
        have hpos : 0 < arctan (t / 2) := by
          rw [← arctan_zero]
          exact arctan_strictMono (by rcases lt_abs.1 ht with h' | h' <;> linarith)
        push_cast at et
        linarith
    refine ⟨abs_le.2 ⟨hs0, by linarith⟩, abs_le.2 ⟨by linarith, ?_⟩⟩
    by_contra h
    push Not at h
    have et := turn_of_ge (t := t) (by linarith)
    push_cast at et
    have hlo := le_arctan_of_le (q := t / 2) (by linarith)
    rw [if_pos (show |s| ≤ 3 / 10 from abs_le.2 ⟨hs0, by linarith⟩),
      if_neg (show ¬|t| ≤ 3 / 10 from fun h' => by linarith [(abs_le.1 h').2])] at hr
    linarith [big t, small (turn s) (abs_le.2
      ⟨by linarith [(arctan_mem_Ioo (t / 2)).2, pi_gt_three], by linarith⟩)]
  obtain ⟨hs, ht⟩ := hin
  refine ⟨hs, ht, ?_⟩
  rw [if_pos hs, if_pos ht] at hr
  rw [kinkHeight, kinkHeight, if_pos hs, if_pos ht]
  have hst' : turn t = turn s + ((-1 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have hmem := twist_mem_Icc (θ := turn s) ⟨by linarith, by linarith⟩
  rw [planeRadius, planeRadius, hst', holeRadius, holeRadius, cos_add_int_mul_two_pi,
    twist_add_int_mul] at hr
  have hne : holeProfile (cos (turn s)) ≠ 0 :=
    (lt_of_lt_of_le one_pos (holeProfile_bounds (neg_one_le_cos _)).1).ne'
  have hc : cos (twist (turn s)) = 0 := by
    have := mul_right_cancel₀ hne hr
    rw [cos_add_int_mul_pi] at this
    norm_num at this
    linarith
  have h1' : sin (twist (turn s)) = 1 := by
    nlinarith [sin_nonneg_of_mem_Icc hmem, sin_sq_add_cos_sq (twist (turn s))]
  rw [hst', twist_add_int_mul, sin_add_int_mul_pi, h1']
  norm_num

/-- The kink has no double point. -/
theorem injective_kink : Function.Injective kink := fun s t h => by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (kinkHeight_lt_of_plane_eq hlt (by rw [h]) (by rw [h])).2.2
    have e := congrArg (fun p : E3 => p 0) h
    simp only [kink_eq_polar, vec_zero] at e
    linarith
  · have := (kinkHeight_lt_of_plane_eq hlt (by rw [h]) (by rw [h])).2.2
    have e := congrArg (fun p : E3 => p 0) h
    simp only [kink_eq_polar, vec_zero] at e
    linarith

/-- The coordinates of the velocity of a differentiable curve. -/
theorem deriv_apply {γ : ℝ → E3} {t : ℝ} (h : DifferentiableAt ℝ γ t) (i : Fin 3) :
    deriv γ t i = deriv (fun s => γ s i) t :=
  (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv).symm

/-- The projection of the kink to the plane has no stationary point. -/
theorem deriv_kink_plane_ne_zero (t : ℝ) :
    ¬(deriv (fun s => kink s 1) t = 0 ∧ deriv (fun s => kink s 2) t = 0) := by
  rcases lt_or_ge |t| (2 / 5) with h | h
  · have hev : ∀ i, (fun s => kink s i) =ᶠ[𝓝 t] fun s => bandPt (turn s) (-1 / 2) i := fun i => by
      filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds h)] with s hs
      rw [kink_eq_bandPt hs.le]
    rw [(hev 1).deriv_eq, (hev 2).deriv_eq]
    simp only [bandPt, vec_one, vec_two]
    have hrs : ContDiff ℝ ∞ fun θ => planeRadius θ (-1 / 2) :=
      (contDiff_const.add (contDiff_const.mul contDiff_twist.cos)).mul contDiff_holeRadius
    have hr : HasDerivAt (fun s => planeRadius (turn s) (-1 / 2))
        (deriv (fun s => planeRadius (turn s) (-1 / 2)) t) t :=
      ((hrs.comp contDiff_turn).differentiable (by simp) t).hasDerivAt
    have hT := (contDiff_turn.differentiable (by simp) t).hasDerivAt
    rintro ⟨h1, h2⟩
    rw [(hr.fun_mul hT.cos).deriv] at h1
    rw [(hr.fun_mul hT.sin).deriv] at h2
    have key : planeRadius (turn t) (-1 / 2) * deriv turn t = 0 := by
      linear_combination cos (turn t) * h2 - sin (turn t) * h1 -
        planeRadius (turn t) (-1 / 2) * deriv turn t * sin_sq_add_cos_sq (turn t)
    rcases mul_eq_zero.1 key with h' | h'
    · linarith [(planeRadius_bounds (θ := turn t) (a := -1 / 2) (by norm_num [abs_le])).1]
    · exact deriv_turn_ne_zero t h'
  · rintro ⟨-, h2⟩
    have hev : (fun s => kink s 2) =ᶠ[𝓝 t] fun s => s := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (eventually_gt_nhds (show (1 : ℝ) / 4 < |t| by linarith))] with s hs
      rw [kink_eq_line hs.le, vec_two]
    rw [hev.deriv_eq, deriv_id''] at h2
    exact one_ne_zero h2

/-- Bounds on the kink in the band. -/
theorem kink_bounds {t : ℝ} (h : |t| ≤ 3 / 10) :
    |kink t 0| ≤ 1 / 2 ∧ |kink t 1| ≤ 5 / 2 ∧ |kink t 2| ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := planeRadius_bounds (θ := turn t) (a := -1 / 2) (by norm_num [abs_le])
  rw [kink, if_pos h, bandPt, vec_zero, vec_one, vec_two, abs_mul, abs_mul, abs_mul,
    abs_of_pos (lt_of_lt_of_le one_pos h1)]
  refine ⟨?_, ?_, ?_⟩
  · have := abs_sin_le_one (twist (turn t))
    norm_num
    linarith
  · nlinarith [abs_cos_le_one (turn t), abs_nonneg (cos (turn t))]
  · nlinarith [abs_sin_le_one (turn t), abs_nonneg (sin (turn t))]

/-- A point with small coordinates lies in the ball. -/
theorem norm_lt_of_bounds {p : E3} (h0 : |p 0| ≤ 8) (h1 : |p 1| ≤ 5 / 2) (h2 : |p 2| ≤ 8) :
    ‖p‖ < 15 := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have a0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [norm_nonneg p]

/-- The kink is a model arc. -/
theorem isModelArc_kink : IsModelArc kink := by
  refine ⟨contDiff_kink, fun t ht => kink_eq_line (by linarith), fun t ht => ?_, injective_kink,
    fun t h0 => deriv_kink_plane_ne_zero t ?_⟩
  · rcases le_or_gt |t| (3 / 10) with h | h
    · obtain ⟨a, b, c⟩ := kink_bounds h
      exact norm_lt_of_bounds (by linarith) b (by linarith)
    · rw [kink_eq_line (by linarith)]
      exact norm_lt_of_bounds (by norm_num) (by norm_num [abs_le]) (by rwa [vec_two])
  · have hd : DifferentiableAt ℝ kink t := contDiff_kink.differentiable (by simp) t
    rw [← deriv_apply hd, ← deriv_apply hd, h0]
    exact ⟨rfl, rfl⟩

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  (contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- The ramp is the identity near zero. -/
theorem ramp_of_le {t : ℝ} (h : |t| ≤ 6) : ramp t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [ramp, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-- The ramp vanishes far away. -/
theorem ramp_of_ge {t : ℝ} (h : 7 ≤ |t|) : ramp t = 0 := by
  rcases le_abs.1 h with h' | h'
  · rw [ramp, smoothTransition.zero_of_nonpos (by linarith : 7 - t ≤ 0), mul_zero, zero_mul]
  · rw [ramp, smoothTransition.zero_of_nonpos (by linarith : 7 + t ≤ 0), mul_zero]

/-- The ramp is no larger than the parameter. -/
theorem abs_ramp_le (t : ℝ) : |ramp t| ≤ |t| := by
  rw [ramp, abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg _),
    abs_of_nonneg (smoothTransition.nonneg _)]
  calc |t| * smoothTransition (7 - t) * smoothTransition (7 + t) ≤ |t| * 1 * 1 := by
        gcongr
        · exact smoothTransition.nonneg _
        · exact smoothTransition.le_one _
        · exact smoothTransition.le_one _
    _ = |t| := by ring

/-- Raising the kink to an increasing height. -/
def raiseKink (u t : ℝ) : E3 := vec ((1 - u) * kink t 0 + u * ramp t) (kink t 1) (kink t 2)

/-- Straightening the projection of the raised kink. -/
def flattenKink (u t : ℝ) : E3 :=
  vec (ramp t) ((1 - u) * kink t 1 + u * (-2)) ((1 - u) * kink t 2 + u * t)

/-- Dropping the straightened kink to the edge line. -/
def dropKink (u t : ℝ) : E3 := vec ((1 - u) * ramp t) (-2) t

/-- The stages fit together. -/
theorem kink_stages : raiseKink 0 = kink ∧ raiseKink 1 = flattenKink 0 ∧
    flattenKink 1 = dropKink 0 ∧ dropKink 1 = fun t => vec 0 (-2) t := by
  refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩
  · simp only [raiseKink, sub_zero, one_mul, zero_mul, add_zero, vec_eta]
  · simp [raiseKink, flattenKink]
  · simp [flattenKink, dropKink]
  · simp [dropKink]

/-- The stages are smooth in both variables. -/
theorem contDiff_kink_stages :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => raiseKink p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => flattenKink p.1 p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => dropKink p.1 p.2 := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => kink p.2 i := fun i =>
    (contDiff_euclidean.1 (contDiff_kink.comp contDiff_snd) i)
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => ramp p.2 := contDiff_ramp.comp contDiff_snd
  exact ⟨contDiff_vec ((hu.mul (hk 0)).add (contDiff_fst.mul hm)) (hk 1) (hk 2),
    contDiff_vec hm ((hu.mul (hk 1)).add (contDiff_fst.mul contDiff_const))
      ((hu.mul (hk 2)).add (contDiff_fst.mul contDiff_snd)),
    contDiff_vec (hu.mul hm) contDiff_const contDiff_snd⟩

/-- Where the kink is straight, its stages are too. -/
theorem kink_straight {t : ℝ} (h : 1 / 4 ≤ |t|) (u : ℝ) :
    raiseKink u t = vec (u * ramp t) (-2) t ∧ flattenKink u t = vec (ramp t) (-2) t := by
  simp only [raiseKink, flattenKink, kink_eq_line h, vec_zero, vec_one, vec_two]
  constructor <;> congr 1 <;> ring

/-- Raising keeps the kink embedded. -/
theorem isModelArc_raiseKink {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsModelArc (raiseKink u) := by
  have hsm : ContDiff ℝ ∞ (raiseKink u) :=
    contDiff_kink_stages.1.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hsm, fun t ht => ?_, fun t ht => ?_, fun s t h => ?_, fun t h0 =>
    deriv_kink_plane_ne_zero t ?_⟩
  · rw [(kink_straight (by linarith) u).1, ramp_of_ge (by linarith), mul_zero]
  · rcases le_or_gt |t| (3 / 10) with h | h
    · obtain ⟨a, b, c⟩ := kink_bounds h
      refine norm_lt_of_bounds ?_ (by simpa [raiseKink] using b)
        (by simp only [raiseKink, vec_two]; linarith)
      simp only [raiseKink, vec_zero, ramp_of_le (by linarith : |t| ≤ 6)]
      obtain ⟨a1, a2⟩ := abs_le.1 a
      obtain ⟨b1, b2⟩ := abs_le.1 h
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
    · rw [(kink_straight (by linarith) u).1]
      refine norm_lt_of_bounds ?_ (by norm_num [abs_le]) (by rwa [vec_two])
      rw [vec_zero, abs_mul, abs_of_nonneg hu.1]
      nlinarith [abs_ramp_le t, abs_nonneg (ramp t), hu.2]
  · have key : ∀ a b : ℝ, a < b → raiseKink u a ≠ raiseKink u b := fun a b hab he => by
      obtain ⟨e0, e1, e2⟩ := eq_vec_iff.1 he
      simp only [raiseKink, vec_zero, vec_one, vec_two] at e0 e1 e2
      obtain ⟨ha, hb, hlt⟩ := kinkHeight_lt_of_plane_eq hab e1 e2
      simp only [kink_eq_polar, vec_zero, ramp_of_le (by linarith : |a| ≤ 6),
        ramp_of_le (by linarith : |b| ≤ 6)] at e0
      rcases hu.1.lt_or_eq with h' | h'
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hlt.le), mul_pos h' (sub_pos.2 hab)]
      · rw [← h'] at e0; linarith
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd h (key _ _ h')
    · exact h'
    · exact absurd h.symm (key _ _ h')
  · have hd : DifferentiableAt ℝ (raiseKink u) t := hsm.differentiable (by simp) t
    have e1 := deriv_apply hd 1
    have e2 := deriv_apply hd 2
    rw [h0] at e1 e2
    exact ⟨e1.symm, e2.symm⟩

/-- Straightening keeps the raised kink embedded. -/
theorem isModelArc_flattenKink {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsModelArc (flattenKink u) := by
  have hsm : ContDiff ℝ ∞ (flattenKink u) :=
    contDiff_kink_stages.2.1.comp (contDiff_const.prodMk contDiff_id)
  have hY : ∀ t, |t| ≤ 3 → |flattenKink u t 2| ≤ 3 := fun t ht => by
    rcases le_or_gt |t| (3 / 10) with h | h
    · obtain ⟨-, -, c⟩ := kink_bounds h
      obtain ⟨c1, c2⟩ := abs_le.1 c
      obtain ⟨b1, b2⟩ := abs_le.1 h
      simp only [flattenKink, vec_two]
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
    · rw [(kink_straight (by linarith) u).2, vec_two]; exact ht
  refine ⟨hsm, fun t ht => ?_, fun t ht => ?_, fun s t h => ?_, fun t h0 => ?_⟩
  · rw [(kink_straight (by linarith) u).2, ramp_of_ge (by linarith)]
  · rcases le_or_gt |t| (3 / 10) with h | h
    · obtain ⟨-, b, -⟩ := kink_bounds h
      obtain ⟨b1, b2⟩ := abs_le.1 b
      refine norm_lt_of_bounds ?_ ?_ ((hY t (by linarith)).trans (by norm_num))
      · simp only [flattenKink, vec_zero]; linarith [abs_ramp_le t]
      · simp only [flattenKink, vec_one]
        rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
    · rw [(kink_straight (by linarith) u).2]
      exact norm_lt_of_bounds (by rw [vec_zero]; linarith [abs_ramp_le t])
        (by norm_num [abs_le]) (by rwa [vec_two])
  · obtain ⟨e0, e1, e2⟩ := eq_vec_iff.1 h
    change flattenKink u s 0 = ramp t at e0
    simp only [flattenKink, vec_zero] at e0
    rcases le_or_gt |s| 3 with hs | hs <;> rcases le_or_gt |t| 3 with ht | ht
    · rwa [ramp_of_le (by linarith), ramp_of_le (by linarith)] at e0
    · have := hY s hs
      rw [h, (kink_straight (by linarith) u).2, vec_two] at this
      linarith
    · have := hY t ht
      rw [← h, (kink_straight (by linarith) u).2, vec_two] at this
      linarith
    · rw [(kink_straight (by linarith) u).2, (kink_straight (by linarith) u).2] at h
      exact congrArg (fun p : E3 => p 2) h
  · have hd : DifferentiableAt ℝ (flattenKink u) t := hsm.differentiable (by simp) t
    rcases lt_or_ge |t| 5 with ht | ht
    · have e := deriv_apply hd 0
      have hev : (fun s => flattenKink u s 0) =ᶠ[𝓝 t] fun s => s := by
        filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds ht)] with s hs
        simp only [flattenKink, vec_zero]
        exact ramp_of_le (by linarith)
      rw [h0, hev.deriv_eq, deriv_id''] at e
      exact zero_ne_one e
    · have e := deriv_apply hd 2
      have hev : (fun s => flattenKink u s 2) =ᶠ[𝓝 t] fun s => s := by
        filter_upwards [continuous_abs.continuousAt.eventually
          (eventually_gt_nhds (show (1 : ℝ) / 4 < |t| by linarith))] with s hs
        rw [(kink_straight hs.le u).2, vec_two]
      rw [h0, hev.deriv_eq, deriv_id''] at e
      exact zero_ne_one e

/-- Dropping keeps the straightened kink embedded. -/
theorem isModelArc_dropKink {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsModelArc (dropKink u) := by
  have hsm : ContDiff ℝ ∞ (dropKink u) :=
    contDiff_kink_stages.2.2.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hsm, fun t ht => ?_, fun t ht => ?_, fun s t h => ?_, fun t h0 => ?_⟩
  · rw [dropKink, ramp_of_ge (by linarith), mul_zero]
  · refine norm_lt_of_bounds ?_ (by simp [dropKink]; norm_num)
      (by simpa [dropKink] using ht)
    simp only [dropKink, vec_zero]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    nlinarith [abs_ramp_le t, abs_nonneg (ramp t), hu.1]
  · exact congrArg (fun p : E3 => p 2) h
  · have e := deriv_apply (hsm.differentiable (by simp) t) 2
    rw [h0] at e
    simp only [dropKink, vec_two, deriv_id''] at e
    exact zero_ne_one e

/-- The angle of a point of the plane. -/
theorem exists_angle (p : E3) :
    ∃ θ ∈ Ioc (-π) π, p 1 = radius p * cos θ ∧ p 2 = radius p * sin θ := by
  have hn : ‖(⟨p 1, p 2⟩ : ℂ)‖ = radius p := by
    rw [Complex.norm_def, Complex.normSq_mk, radius, sq, sq]
  refine ⟨Complex.arg ⟨p 1, p 2⟩, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_, ?_⟩
  · rw [← hn]; exact (Complex.norm_mul_cos_arg (⟨p 1, p 2⟩ : ℂ)).symm
  · rw [← hn]; exact (Complex.norm_mul_sin_arg (⟨p 1, p 2⟩ : ℂ)).symm

/-- A point of a band point's plane has the distance `planeRadius` from the axis. -/
theorem radius_bandPt {θ a : ℝ} (ha : |a| ≤ 1 / 2) :
    radius (bandPt θ a) = planeRadius θ a ∧
      bandPt θ a 1 / radius (bandPt θ a) = cos θ := by
  have hp : 0 < planeRadius θ a := lt_of_lt_of_le one_pos (planeRadius_bounds ha).1
  have e : radius (bandPt θ a) = planeRadius θ a := by
    rw [radius, bandPt, vec_one, vec_two, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
      mul_one, sqrt_sq hp.le]
  refine ⟨e, ?_⟩
  rw [e, bandPt, vec_one]
  exact mul_div_cancel_left₀ _ hp.ne'

/-- A point of the band in the neck is a point of the twisted part. -/
theorem isBand_bandPt_neck {q a : ℝ} (hq : |q| ≤ 1 / 8) (ha : |a| ≤ 1 / 2) :
    IsBand (bandPt (π - arctan q) a) ∧
      neckWidth (bandPt (π - arctan q) a) = 1 / 4 - a ^ 2 := by
  have hq4 : |q| ≤ 1 / 4 := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  set φ := neckTwist q with hφ
  have hl : 1 ≤ 3 / 2 + a * cos φ := by
    nlinarith [abs_le.1 (abs_cos_le_one φ)]
  have hw : neckWidth (bandPt (π - arctan q) a) = 1 / 4 - a ^ 2 := by
    simp only [neckWidth, bandPt_neck hq4, vec_zero, vec_one, ← hφ]
    linear_combination (-a ^ 2) * sin_sq_add_cos_sq φ
  refine ⟨⟨?_, ?_, by rw [hw]; nlinarith⟩, hw⟩
  · simp only [bandPt_neck hq4, vec_one, vec_two, ← hφ, neg_neg, abs_mul,
      abs_of_pos (lt_of_lt_of_le one_pos hl)]
    nlinarith [abs_nonneg q]
  · have hd : (3 / 2 + a * cos φ) * q / (3 / 2 + a * cos φ) = q := by
      exact mul_div_cancel_left₀ q (lt_of_lt_of_le one_pos hl).ne'
    simp only [neckLevel, bandPt_neck hq4, vec_zero, vec_one, vec_two, ← hφ, neg_neg]
    rw [hd, ← hφ]
    ring

/-- The band lies in the model surface. -/
theorem bandPt_mem_surface (θ : ℝ) {a : ℝ} (ha : |a| ≤ 1 / 2) : bandPt θ a ∈ surface := by
  rcases exists_neck_or_flat θ with ⟨q, k, hq, rfl⟩ | ⟨hs, hc⟩
  · rw [bandPt_add_int_mul]
    exact Or.inr (isBand_bandPt_neck hq (by rw [abs_mul, abs_zpow]; simpa using ha)).1
  · obtain ⟨hr, hcos⟩ := radius_bandPt (θ := θ) ha
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    obtain ⟨R1, -, R3⟩ := holeRadius_bounds θ
    obtain ⟨c1, c2⟩ := abs_le.1 (abs_cos_le_one (twist θ))
    have hlow : 1 ≤ 3 / 2 + a * cos (twist θ) ∧ 3 / 2 + a * cos (twist θ) ≤ 2 :=
      ⟨by nlinarith, by nlinarith⟩
    refine Or.inl ⟨by simp [bandPt, hs], ?_, ?_, ?_⟩
    · simp only [bandPt, vec_one, planeRadius]
      rcases le_or_gt 0 (cos θ) with h | h
      · have := mul_nonneg (mul_nonneg (le_trans zero_le_one hlow.1)
          (le_trans zero_le_one R1)) h
        linarith
      · nlinarith
    · rw [hole, hcos, hr, planeRadius, holeRadius]
      rw [holeRadius] at R1
      nlinarith
    · have hp := (planeRadius_bounds (θ := θ) ha).1
      simp only [bandPt, vec_one, vec_two, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hp)]
      nlinarith

/-- Outside the cone of the neck the angle keeps away from `±π`. -/
theorem abs_le_of_cone {θ : ℝ} (h : |θ| ≤ π + 1 / 16) (hc : -cos θ ≤ 8 * |sin θ|) :
    |θ| ≤ π - 1 / 16 := by
  by_contra hn
  push Not at hn
  set a := π - |θ| with ha
  have ha1 : |a| ≤ 1 / 16 := by rw [ha, abs_le]; constructor <;> linarith
  have hcos : cos θ = -cos a := by rw [ha, cos_pi_sub, cos_abs, neg_neg]
  have hsin : |sin θ| = |sin a| := by
    rw [ha, sin_pi_sub]
    rcases abs_choice θ with h' | h' <;> simp [h', sin_neg]
  rw [hcos, hsin, neg_neg] at hc
  have h9 := one_sub_sq_div_two_le_cos (x := a)
  have := (abs_sin_le_abs (x := a)).trans ha1
  nlinarith [abs_le.1 ha1]

/-- The kink runs on the edge of the model surface. -/
theorem kink_mem_edge (t : ℝ) : kink t ∈ edge := by
  rcases le_or_gt (1 / 4) |t| with h | h
  · rw [kink_eq_line h]
    exact Or.inl ⟨⟨rfl, le_of_eq (vec_one _ _ _).symm, (hole_pos_of_eq (vec_one _ _ _)).le,
      by simp only [vec_one, vec_two, neg_neg]; linarith⟩, Or.inl (vec_one _ _ _)⟩
  rw [kink_eq_bandPt (by linarith)]
  have ha : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_le]
  have hneck : ∀ q : ℝ, |q| ≤ 1 / 8 → ∀ k : ℤ,
      bandPt (π - arctan q + k * (2 * π)) (-1 / 2) ∈ edge := fun q hq k => by
    rw [bandPt_add_int_mul]
    have habs : |(-1 : ℝ) ^ k * (-1 / 2)| = 1 / 2 := by rw [abs_mul, abs_zpow]; norm_num
    have hb := isBand_bandPt_neck hq (a := (-1) ^ k * (-1 / 2)) habs.le
    exact Or.inr ⟨hb.1, hb.2.trans (by rw [← sq_abs, habs]; norm_num)⟩
  rcases le_or_gt (1 / 8) |t| with h8 | h8
  · have hq : |t / 2| ≤ 1 / 8 := by rw [abs_div, abs_two]; linarith
    rcases le_abs.1 h8 with h' | h'
    · rw [turn_of_ge h']; exact hneck _ hq _
    · rw [turn_of_le (by linarith)]; simpa using hneck _ hq 0
  rcases exists_neck_or_flat (turn t) with ⟨q, k, hq, he⟩ | ⟨-, hc⟩
  · rw [he]; exact hneck q hq k
  have hbound : |turn t| ≤ π + 1 / 16 := by
    have hat : |arctan (t / 2)| ≤ 1 / 16 := by
      have h16 : arctan (1 / 16 : ℝ) ≤ 1 / 16 := by
        have := le_tan (show 0 ≤ arctan (1 / 16 : ℝ) by
          rw [← arctan_zero]; exact arctan_strictMono.monotone (by norm_num))
          (arctan_mem_Ioo _).2
        rwa [tan_arctan] at this
      obtain ⟨t1, t2⟩ := abs_lt.1 h8
      have := arctan_strictMono.monotone (show -(1 / 16 : ℝ) ≤ t / 2 by linarith)
      rw [arctan_neg] at this
      exact abs_le.2 ⟨by linarith,
        (arctan_strictMono.monotone (show t / 2 ≤ 1 / 16 by linarith)).trans h16⟩
    obtain ⟨a1, a2⟩ := abs_le.1 hat
    have h3 := smoothTransition.nonneg (4 * t + 1 / 2)
    have h4 := smoothTransition.le_one (4 * t + 1 / 2)
    rw [abs_le]
    constructor <;> unfold turn <;> nlinarith [pi_pos]
  have h0 := twist_eq_zero (abs_le_of_cone hbound hc)
  obtain ⟨hr, hcos⟩ := radius_bandPt (θ := turn t) ha
  have hR : planeRadius (turn t) (-1 / 2) = holeRadius (turn t) := by
    rw [planeRadius, h0, cos_zero]; ring
  have hhole : hole (bandPt (turn t) (-1 / 2)) = 0 := by
    rw [hole, hcos, hr, hR, holeRadius, sub_self]
  obtain ⟨R1, -, R3⟩ := holeRadius_bounds (turn t)
  refine Or.inl ⟨⟨by simp [bandPt, h0], ?_, hhole.ge, ?_⟩, Or.inr hhole⟩
  · simp only [bandPt, vec_one, hR]
    linarith
  · simp only [bandPt, vec_one, vec_two, hR, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos R1)]
    nlinarith

/-- The angles met by the kink on the band. -/
theorem exists_turn_eq {θ : ℝ} (h : |θ| ≤ π + arctan (1 / 5)) :
    ∃ t, |t| ≤ 2 / 5 ∧ turn t = θ := by
  have e1 : turn (-(2 / 5)) = π + arctan (1 / 5) := by
    rw [turn_of_le (by norm_num), show -(2 / 5 : ℝ) / 2 = -(1 / 5) by norm_num, arctan_neg]; ring
  have e2 : turn (2 / 5) = -(π + arctan (1 / 5)) := by
    rw [turn_of_ge (by norm_num), show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num]; push_cast; ring
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (-(2 / 5) : ℝ) ≤ 2 / 5)
    contDiff_turn.continuous.continuousOn (show θ ∈ Icc (turn (2 / 5)) (turn (-(2 / 5))) by
      rw [e1, e2]; exact ⟨(abs_le.1 h).1, (abs_le.1 h).2⟩)
  exact ⟨t, abs_le.2 ht, he⟩

/-- The range of the kink is the edge of the model surface. -/
theorem range_kink : range kink = edge := by
  refine Subset.antisymm (range_subset_iff.2 kink_mem_edge) fun p hp => ?_
  rcases hp with ⟨⟨h0, h1, h2, h3⟩, he | he⟩ | ⟨⟨h1, h2, -⟩, hw⟩
  · refine ⟨p 2, ?_⟩
    rw [kink_eq_line (by rw [he] at h3; linarith)]
    exact (eq_vec_iff.2 ⟨h0, he, rfl⟩).symm
  · have hr := one_le_radius h2
    obtain ⟨θ, ⟨hθ1, hθ2⟩, e1, e2⟩ := exists_angle p
    rw [e1, e2, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hr)] at h3
    have hθ : |θ| ≤ π - 1 / 16 := abs_le_of_cone
      ((abs_le.2 ⟨hθ1.le, hθ2⟩).trans (by linarith)) (by nlinarith)
    obtain ⟨t, ht, hte⟩ := exists_turn_eq (θ := θ) (by
      have : 0 < arctan (1 / 5 : ℝ) := by
        rw [← arctan_zero]; exact arctan_strictMono (by norm_num)
      linarith)
    refine ⟨t, ?_⟩
    have hR : radius p = holeRadius θ := by
      rw [hole] at he
      rw [holeRadius, ← show p 1 / radius p = cos θ by
        rw [e1, mul_div_cancel_left₀ _ (by linarith : radius p ≠ 0)]]
      linarith
    rw [kink_eq_bandPt ht, hte, eq_comm, bandPt, eq_vec_iff]
    have hpr : planeRadius θ (-1 / 2) = radius p := by
      rw [planeRadius, twist_eq_zero hθ, cos_zero, hR]; ring
    rw [hpr, twist_eq_zero hθ, sin_zero, mul_zero]
    exact ⟨h0, e1, e2⟩
  · rw [neckWidth] at hw
    set q := p 2 / -p 1 with hq
    set φ := neckTwist q with hφ
    have hl : 1 ≤ -p 1 := by nlinarith
    have hq8 : |q| ≤ 1 / 8 := by
      rw [hq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < -p 1), div_le_iff₀ (by linarith)]
      linarith
    set a := (-p 1 - 3 / 2) * cos φ + p 0 * sin φ with ha
    have hlev : (-p 1 - 3 / 2) * sin φ - p 0 * cos φ = 0 := h2
    have hpb : p = bandPt (π - arctan q) a := by
      rw [bandPt_neck (by linarith), ← hφ, eq_vec_iff]
      have hX : -p 1 - 3 / 2 = a * cos φ := by
        rw [ha]; linear_combination sin φ * hlev - (-p 1 - 3 / 2) * sin_sq_add_cos_sq φ
      refine ⟨by rw [ha]; linear_combination (-cos φ) * hlev - p 0 * sin_sq_add_cos_sq φ,
        by linarith, ?_⟩
      rw [show 3 / 2 + a * cos φ = -p 1 by linarith, hq, mul_div_cancel₀]
      linarith
    have ha2 : a = 1 / 2 ∨ a = -(1 / 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (show a ^ 2 = (1 / 2) ^ 2 by
        rw [ha]
        linear_combination (p 1 ^ 2 + 3 * p 1 + 9 / 4 + p 0 ^ 2) * sin_sq_add_cos_sq φ -
          ((-p 1 - 3 / 2) * sin φ - p 0 * cos φ) * hlev - hw)
    have hb : |arctan q| ≤ arctan (1 / 5) := by
      rw [abs_le, ← arctan_neg]
      obtain ⟨q1, q2⟩ := abs_le.1 hq8
      exact ⟨arctan_strictMono.monotone (by linarith), arctan_strictMono.monotone (by linarith)⟩
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    rcases ha2 with e | e
    · obtain ⟨t, ht, hte⟩ := exists_turn_eq
        (θ := π - arctan q + ((-1 : ℤ) : ℝ) * (2 * π))
        (by rw [abs_le]; push_cast; constructor <;> linarith [pi_gt_three])
      refine ⟨t, ?_⟩
      rw [kink_eq_bandPt ht, hte, bandPt_add_int_mul, hpb, e]
      norm_num
    · obtain ⟨t, ht, hte⟩ := exists_turn_eq (θ := π - arctan q)
        (abs_le.2 ⟨by linarith [pi_gt_three], by linarith⟩)
      refine ⟨t, ?_⟩
      rw [kink_eq_bandPt ht, hte, hpb, e]
      norm_num

end Knot.GordonLitherland.Crosscap
