/-
Lemmas only: the planar functions of a sheet parallel to a part of the edge.
-/
import Canon.Lemmas.Port.Analysis.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-!
# The profile of a parallel sheet

Over a part of the edge where a function `s` is nonnegative the sheet lies at height half a unit,
and it comes down to the edge at `s = -1 / 2` along the ledge.  The signed distance `u` to it is
turned into a point of the circle by a Cayley transform, whose gauge and lift give the height and
the suture function of the cut.  On the far side `0 < u` the two stay independent along the way
from the uncut piece.

## Main definitions

* `FloerLinks.Detection.Collar.ledge`, `turn`, `gauge`, `lift`

## Main results

* `FloerLinks.Detection.Collar.det_pos`: the Jacobian on the far side.
-/

noncomputable section

open Set Complex
open scoped ContDiff

namespace FloerLinks.Detection.Collar

/-- The height of the sheet over a value of the function on the edge. -/
def ledge (s : ℝ) : ℝ := Real.smoothTransition (s + 1) - 1 / 2

/-- The gauge `|turn - 1|²` of a signed distance. -/
def gauge (u : ℝ) : ℝ := 16 * u ^ 2 / (1 + 4 * u ^ 2)

/-- The size of the imaginary part of a turned distance, with the sign of the distance. -/
def lift (u : ℝ) : ℝ := 4 * u / (1 + 4 * u ^ 2)

/-- The point of the circle of a signed distance; `a` is `1` or `-1`. -/
def turn (a u : ℝ) : ℂ := ((1 - gauge u / 2 : ℝ) : ℂ) - ((a * lift u : ℝ) : ℂ) * I

variable {a u u' s s' : ℝ}

/-- The ledge is smooth. -/
theorem contDiff_ledge : ContDiff ℝ ∞ ledge :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const

/-- The gauge is smooth. -/
theorem contDiff_gauge : ContDiff ℝ ∞ gauge :=
  (contDiff_const.mul (contDiff_id.pow 2)).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun u => by positivity

/-- The lift is smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  (contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun u => by positivity

/-- The turn is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ (turn a) :=
  (ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_gauge.div_const 2))).sub
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_lift)).mul contDiff_const)

/-- From zero on the ledge is at a half. -/
theorem ledge_of_nonneg (h : 0 ≤ s) : ledge s = 1 / 2 := by
  rw [ledge, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Up to minus one the ledge is at minus a half. -/
theorem ledge_of_le (h : s ≤ -1) : ledge s = -(1 / 2) := by
  rw [ledge, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The ledge is at most a half in size. -/
theorem abs_ledge_le (s : ℝ) : |ledge s| ≤ 1 / 2 := by
  rw [ledge, abs_le]
  constructor <;>
    linarith [Real.smoothTransition.nonneg (s + 1), Real.smoothTransition.le_one (s + 1)]

/-- The ledge does not fall. -/
theorem monotone_ledge : Monotone ledge := fun s s' h =>
  sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) _

/-- Between minus one and zero the ledge rises strictly. -/
theorem strictMonoOn_ledge : StrictMonoOn ledge (Icc (-1) 0) := fun s hs s' hs' h =>
  sub_lt_sub_right (Port.smoothTransition_strictMonoOn ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by linarith)) _

/-- The ledge crosses zero at minus a half. -/
theorem ledge_neg_half : ledge (-1 / 2) = 0 := by
  rw [ledge, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Port.smoothTransition_half, sub_self]

/-- The ledge is positive exactly above minus a half. -/
theorem ledge_pos_iff : 0 < ledge s ↔ -1 / 2 < s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hs
    linarith [monotone_ledge (not_lt.1 hs), ledge_neg_half]
  · rcases le_or_gt 0 s with h0 | h0
    · rw [ledge_of_nonneg h0]
      norm_num
    · exact ledge_neg_half ▸ strictMonoOn_ledge ⟨by norm_num, by norm_num⟩
        ⟨by linarith, h0.le⟩ h

/-- The only zero of the ledge is minus a half. -/
theorem ledge_eq_zero_iff : ledge s = 0 ↔ s = -1 / 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ ledge_neg_half⟩
  rcases lt_trichotomy s (-1 / 2) with hs | hs | hs
  · rcases le_or_gt s (-1) with h1 | h1
    · rw [ledge_of_le h1] at h
      norm_num at h
    · exact absurd h (ledge_neg_half ▸ strictMonoOn_ledge ⟨h1.le, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hs).ne
  · exact hs
  · exact absurd h (ledge_pos_iff.2 hs).ne'

/-- The slope of the ledge is not negative. -/
theorem deriv_ledge_nonneg (s : ℝ) : 0 ≤ deriv ledge s :=
  monotone_ledge.deriv_nonneg

/-- At its zero the slope of the ledge is positive. -/
theorem deriv_ledge_neg_half : 0 < deriv ledge (-1 / 2) := by
  have h := Port.deriv_smoothTransition_pos (x := -1 / 2 + 1) (by norm_num) (by norm_num)
  have e : deriv ledge (-1 / 2) = deriv (fun s => Real.smoothTransition (s + 1)) (-1 / 2) :=
    deriv_sub_const _
  rwa [e, deriv_comp_add_const]

/-- Outside the unit interval about zero the ledge is flat. -/
theorem deriv_ledge_of_one_le_abs (h : 1 ≤ |s|) : deriv ledge s = 0 := by
  refine IsLocalExtr.deriv_eq_zero ?_
  rcases le_abs.1 h with h1 | h1
  · refine Or.inr (Filter.Eventually.of_forall fun x => ?_)
    rw [ledge_of_nonneg (s := s) (by linarith)]
    exact le_trans (le_abs_self _) (abs_ledge_le x)
  · refine Or.inl (Filter.Eventually.of_forall fun x => ?_)
    rw [ledge_of_le (s := s) (by linarith)]
    exact (abs_le.1 (abs_ledge_le x)).1

/-- The gauge is not negative. -/
theorem gauge_nonneg (u : ℝ) : 0 ≤ gauge u := by rw [gauge]; positivity

/-- Off zero the gauge is positive. -/
theorem gauge_pos (h : u ≠ 0) : 0 < gauge u := by
  have : 0 < u ^ 2 := by positivity
  rw [gauge]; positivity

/-- From a half on in size the gauge is at least two. -/
theorem two_le_gauge (h : 1 / 2 ≤ |u|) : 2 ≤ gauge u := by
  rw [gauge, le_div_iff₀ (by positivity)]
  nlinarith [sq_abs u]

/-- On the nonnegative numbers the gauge does not fall. -/
theorem monotoneOn_gauge : MonotoneOn gauge (Ici 0) := fun u hu u' hu' h => by
  rw [gauge, gauge, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (mem_Ici.1 hu) h 2]

/-- The lift is at most one in size. -/
theorem abs_lift_le (u : ℝ) : |lift u| ≤ 1 := by
  have h0 : 0 ≤ (2 * |u| - 1) ^ 2 := sq_nonneg _
  rw [lift, abs_div, abs_of_pos (show (0 : ℝ) < 1 + 4 * u ^ 2 by positivity),
    div_le_one (by positivity), abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  nlinarith [sq_abs u]

/-- The derivative of the gauge. -/
theorem hasDerivAt_gauge (u : ℝ) : HasDerivAt gauge (32 * u / (1 + 4 * u ^ 2) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => 16 * u ^ 2) (32 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul 16).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun u : ℝ => 1 + 4 * u ^ 2) (8 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 4).const_add 1).congr_deriv (by push_cast; ring)
  exact (h1.div h2 (by positivity)).congr_deriv (by field_simp; ring)

/-- The derivative of the lift. -/
theorem hasDerivAt_lift (u : ℝ) :
    HasDerivAt lift (4 * (1 - 4 * u ^ 2) / (1 + 4 * u ^ 2) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => 4 * u) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
  have h2 : HasDerivAt (fun u : ℝ => 1 + 4 * u ^ 2) (8 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 4).const_add 1).congr_deriv (by push_cast; ring)
  exact (h1.div h2 (by positivity)).congr_deriv (by field_simp; ring)

/-- The real part of the turn. -/
@[simp] theorem turn_re (a u : ℝ) : (turn a u).re = 1 - gauge u / 2 := by simp [turn]

/-- The imaginary part of the turn. -/
@[simp] theorem turn_im (a u : ℝ) : (turn a u).im = -(a * lift u) := by simp [turn]

/-- The squared distance of the turn from one is the gauge. -/
theorem normSq_turn_sub_one (ha : a ^ 2 = 1) (u : ℝ) : normSq (turn a u - 1) = gauge u := by
  rw [normSq_apply]
  simp only [sub_re, sub_im, turn_re, turn_im, one_re, one_im, sub_zero]
  rw [show -(a * lift u) * -(a * lift u) = a ^ 2 * lift u ^ 2 by ring, ha, gauge, lift]
  field_simp
  ring

/-- The turn stays on the circle. -/
theorem norm_turn (ha : a ^ 2 = 1) (u : ℝ) : ‖turn a u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply, turn_re,
    turn_im, show -(a * lift u) * -(a * lift u) = a ^ 2 * lift u ^ 2 by ring, ha, gauge, lift]
  field_simp
  ring

/-- The turn is one exactly at zero. -/
theorem turn_eq_one_iff (ha : a ^ 2 = 1) : turn a u = 1 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, turn, gauge, lift]⟩
  by_contra hu
  have := normSq_turn_sub_one ha u
  rw [h, sub_self, map_zero] at this
  exact (gauge_pos hu).ne this

/-- On the far side of the sheet, at a point where the mixed suture function is not positive, the
height of the cut and that function are independent in the height `h` and the function `s`; here
`d` is the slope of the ledge and `c` the factor of `s`. -/
theorem det_pos {u h s t c d η : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (hη : 0 < η) (hs : s ≤ 0)
    (ht : 0 ≤ t) (hc : 0 < c) (hd : 0 ≤ d) :
    let m' := deriv gauge u
    let k := t * (m' * s + h * deriv lift u)
    0 < (gauge u + m' * h / η) * (c - d * k) - -(d * m' * h) * (k / η + t * lift u) := by
  have e : (gauge u + deriv gauge u * h / η) *
        (c - d * (t * (deriv gauge u * s + h * deriv lift u))) -
      -(d * deriv gauge u * h) *
        (t * (deriv gauge u * s + h * deriv lift u) / η + t * lift u) =
      gauge u * c + deriv gauge u * h * c / η + d * t * (gauge u * deriv gauge u) * (-s) +
        d * t * h * (deriv gauge u * lift u - gauge u * deriv lift u) := by
    field_simp
    ring
  simp only [e]
  have hm : 0 < deriv gauge u := by rw [(hasDerivAt_gauge u).deriv]; positivity
  have hw : deriv gauge u * lift u - gauge u * deriv lift u =
      64 * u ^ 2 / (1 + 4 * u ^ 2) ^ 2 := by
    rw [(hasDerivAt_gauge u).deriv, (hasDerivAt_lift u).deriv, gauge, lift]
    field_simp
    ring
  have := gauge_pos hu.ne'
  have : 0 ≤ -s := neg_nonneg.2 hs
  rw [hw]
  positivity

end FloerLinks.Detection.Collar

end
