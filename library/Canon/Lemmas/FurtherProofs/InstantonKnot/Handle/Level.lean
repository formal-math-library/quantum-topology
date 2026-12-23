/-
A function on the product of the line and the three-space whose zeros are a plane with a handle.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A plane with a handle

In the product of the line and the three-space the zeros of the function `level` are the points of
height zero outside the tube `spread < 1 / 4` round the ellipse `t ^ 2 + 4 * x₀ ^ 2 = 1`.  In the
tube they form a handle, which leaves the tube upwards at one end and comes back at the other.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.ramp`: the height, made constant from `1 / 2` on.
* `FurtherProofs.InstantonKnot.Handle.spread`: the distance from the ellipse.
* `FurtherProofs.InstantonKnot.Handle.level`: the function.
* `FurtherProofs.InstantonKnot.Handle.turn`: a map to the circle that goes round it once along the
  handle.

## Main results

* `FurtherProofs.InstantonKnot.Handle.fderiv_level_ne_zero`: its zeros are regular.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- The height, made constant from `1 / 2` on. -/
def ramp (t : ℝ) : ℝ := t + Real.smoothTransition (4 * t - 1) * (1 - t)

/-- The distance from the ellipse. -/
def spread (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1) ^ 2 + 4 * p.2 1 ^ 2 + 4 * p.2 2 ^ 2

/-- The part of the function that is zero outside the tube. -/
def bump (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp 8 * expNegInvGlue (1 / 4 - spread p)

/-- The function whose zeros are a plane with a handle. -/
def level (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ := ramp p.1 - bump p

open Classical in
/-- Twice the angle round the ellipse.  It goes round the circle once along the handle, which it
meets at right angles, and is `-1` on the plane. -/
def turn (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if p.1 = 0 then -1 else (p.1 + 2 * p.2 0 * Complex.I) ^ 2 / (p.1 ^ 2 + 4 * p.2 0 ^ 2)

variable {t : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

theorem ramp_of_le (h : t ≤ 1 / 4) : ramp t = t := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem ramp_of_half_le (h : 1 / 2 ≤ t) : ramp t = 1 := by
  rw [ramp, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := by
  rcases le_total (1 / 2) t with h | h
  · exact (ramp_of_half_le h).le
  · have := Real.smoothTransition.le_one (4 * t - 1)
    rw [ramp]
    nlinarith

theorem ramp_pos (h : 0 < t) : 0 < ramp t := by
  rcases le_total (1 / 2) t with h' | h'
  · rw [ramp_of_half_le h']
    exact one_pos
  · have := Real.smoothTransition.nonneg (4 * t - 1)
    rw [ramp]
    nlinarith

theorem ramp_nonpos_iff : ramp t ≤ 0 ↔ t ≤ 0 :=
  ⟨fun h => not_lt.1 fun h' => h.not_gt (ramp_pos h'), fun h => by
    rwa [ramp_of_le (by linarith)]⟩

theorem ramp_eq_zero_iff : ramp t = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, ramp_of_le (by norm_num)]⟩
  rw [← ramp_of_le ((ramp_nonpos_iff.1 h.le).trans (by norm_num)), h]

theorem deriv_ramp_zero : deriv ramp 0 = 1 :=
  ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)) fun _ ht => ramp_of_le (le_of_lt ht))).deriv

theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  (((((contDiff_fst.pow 2).add (contDiff_const.mul ((contDiff_coord 0).pow 2))).sub
    contDiff_const).pow 2).add (contDiff_const.mul ((contDiff_coord 1).pow 2))).add
      (contDiff_const.mul ((contDiff_coord 2).pow 2))

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_spread))

theorem contDiff_level : ContDiff ℝ ∞ level :=
  (contDiff_ramp.comp contDiff_fst).sub contDiff_bump

theorem spread_nonneg (p : ℝ × EuclideanSpace ℝ (Fin 3)) : 0 ≤ spread p := by
  unfold spread
  positivity

theorem bump_nonneg (p : ℝ × EuclideanSpace ℝ (Fin 3)) : 0 ≤ bump p :=
  mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)

theorem bump_eq_zero_iff : bump p = 0 ↔ 1 / 4 ≤ spread p := by
  rw [bump, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', expNegInvGlue.zero_iff_nonpos,
    sub_nonpos]

/-- The tube lies over the ball. -/
theorem norm_lt_of_spread_lt (h : spread p < 1 / 4) :
    ‖p.2‖ < 3 / 4 := by
  rw [spread] at h
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 3 / 2), sq_nonneg p.1, sq_nonneg (p.2 1),
    sq_nonneg (p.2 2)]

/-- The tube is bounded. -/
theorem spread_of_two_le (h : 2 ≤ |p.1|) : 1 / 4 ≤ spread p := by
  have h1 : 3 ≤ p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1 := by
    nlinarith [sq_abs p.1, sq_nonneg (p.2 0)]
  rw [spread]
  nlinarith [sq_nonneg (p.2 1), sq_nonneg (p.2 2)]

/-- Near the points away from the tube the function is the height. -/
theorem level_eventuallyEq (h : 3 / 4 < ‖p.2‖) : level =ᶠ[𝓝 p] fun p => ramp p.1 := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds h] with q hq
  rw [level, bump_eq_zero_iff.2 (not_lt.1 fun h' => (norm_lt_of_spread_lt h').not_gt hq), sub_zero]

theorem fderiv_spread (p v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ spread p v = 4 * (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1) * (p.1 * v.1 + 4 * p.2 0 * v.2 0) +
      8 * p.2 1 * v.2 1 + 8 * p.2 2 * v.2 2 := by
  have h (i : Fin 3) : HasDerivAt (fun s : ℝ => (p + s • v).2 i) (v.2 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 i)).const_add (p.2 i)
  have h' : HasDerivAt (fun s : ℝ => (p + s • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have h1 := (((((h'.pow 2).add (((h 0).pow 2).const_mul 4)).sub_const 1).pow 2).add
    (((h 1).pow 2).const_mul 4)).add (((h 2).pow 2).const_mul 4)
  have h2 : HasFDerivAt spread (fderiv ℝ spread p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_spread.differentiable (by simp) p).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  rw [one_smul] at h3
  refine (h3.unique h1).trans ?_
  simp
  ring

theorem fderiv_level (p v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ level p v =
      deriv ramp p.1 * v.1 + (1 / 4 - spread p)⁻¹ ^ 2 * bump p * fderiv ℝ spread p v := by
  have h1 : HasDerivAt expNegInvGlue ((1 / 4 - spread p)⁻¹ ^ 2 * expNegInvGlue (1 / 4 - spread p))
      (1 / 4 - spread p) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 4 - spread p)
  have h2 := (h1.comp_hasFDerivAt p
    ((contDiff_spread.differentiable (by simp) p).hasFDerivAt.const_sub (1 / 4))).const_mul
      (Real.exp 8)
  have h3 := ((contDiff_ramp.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).sub h2
  rw [show fderiv ℝ level p = _ from h3.fderiv, bump]
  simp
  ring

/-- Away from the tube the zeros are the plane. -/
theorem level_eq_zero_iff (h : 3 / 4 < ‖p.2‖) : level p = 0 ↔ p.1 = 0 := by
  rw [(level_eventuallyEq h).self_of_nhds, ramp_eq_zero_iff]

/-- Away from the tube the function grows upwards. -/
theorem fderiv_level_pos (hp : level p = 0) (h : 3 / 4 < ‖p.2‖) : 0 < fderiv ℝ level p (1, 0) := by
  rw [fderiv_level, (level_eq_zero_iff h).1 hp, deriv_ramp_zero,
    bump_eq_zero_iff.2 (not_lt.1 fun h' => (norm_lt_of_spread_lt h').not_gt h)]
  simp

/-- In the tube the zeros of the function are above the plane. -/
theorem bump_le_one (h : level p = 0) : bump p ≤ 1 := by
  rw [← sub_eq_zero.1 h]
  exact ramp_le_one _

theorem spread_pos (h : level p = 0) : 0 < spread p := by
  refine (spread_nonneg p).lt_of_ne fun h0 => (bump_le_one h).not_gt ?_
  rw [bump, ← h0, expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
  norm_num

/-- **The zeros of the function are regular.** -/
theorem fderiv_level_ne_zero (h : level p = 0) : fderiv ℝ level p ≠ 0 := fun h0 => by
  have hD (v : ℝ × EuclideanSpace ℝ (Fin 3)) := (fderiv_level p v).symm.trans (by rw [h0])
  rcases eq_or_ne (bump p) 0 with hb | hb
  · have h1 : p.1 = 0 := ramp_eq_zero_iff.1 ((sub_eq_zero.1 h).trans hb)
    simpa [hb, h1, deriv_ramp_zero] using hD (1, 0)
  have hu : 0 < 1 / 4 - spread p := sub_pos.2 (not_le.1 (mt bump_eq_zero_iff.2 hb))
  have hk : (1 / 4 - spread p)⁻¹ ^ 2 * bump p ≠ 0 := mul_ne_zero (by positivity) hb
  have ht : 0 < p.1 := by
    rw [← not_le, ← ramp_nonpos_iff, sub_eq_zero.1 h, not_le]
    exact (bump_nonneg p).lt_of_ne hb.symm
  have hs := spread_pos h
  simp only [fderiv_spread] at hD
  generalize (1 / 4 - spread p)⁻¹ ^ 2 * bump p = k at hk hD
  have h1 : p.2 1 = 0 := by simpa [hk] using hD (0, EuclideanSpace.single 1 1)
  have h2 : p.2 2 = 0 := by simpa [hk] using hD (0, EuclideanSpace.single 2 1)
  have h3 : p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1 ≠ 0 := fun h3 => hs.ne' (by simp [spread, h1, h2, h3])
  have h4 : p.2 0 = 0 := by simpa [hk, h3] using hD (0, EuclideanSpace.single 0 1)
  have h5 : deriv ramp p.1 = 0 := by
    have h5 : 1 / 2 < p.1 := by
      simp only [spread, h1, h2, h4] at hu
      nlinarith
    exact ((hasDerivAt_const p.1 (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h5) fun t ht => ramp_of_half_le (le_of_lt ht))).deriv
  have h6 := hD (1, 0)
  rw [h5] at h6
  exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero four_ne_zero h3) ht.ne') (by simpa using h6)

end FurtherProofs.InstantonKnot.Handle

end
