import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The curve with one kink

The curves behind the long knots used as examples, with one kink on the first axis. The curve is
`t ↦ (t (1 - a b t), a e b t, c t b t)` for a smooth even bump `b` on `[-1, 1]` with `b (±1/2) = 1`,
so that for `a = 1` its projection crosses itself exactly at the parameters `±1/2`.
-/

open scoped ContDiff

namespace Knot.LongKnot.Kink

/-- The bump: a smooth even function, zero outside `(-1, 1)`, equal to `1` at `±1/2`. -/
noncomputable def bump (t : ℝ) : ℝ := expNegInvGlue (1 - t ^ 2) / expNegInvGlue (3 / 4)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  unfold bump
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _

/-- The bump is nonnegative. -/
theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- Outside `(-1, 1)` the bump vanishes. -/
theorem bump_eq_zero {t : ℝ} (h : 1 ≤ |t|) : bump t = 0 := by
  have h2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  simp [bump, expNegInvGlue.zero_of_nonpos (show 1 - t ^ 2 ≤ 0 by linarith)]

/-- Inside `(-1, 1)` the bump is positive. -/
theorem bump_pos {t : ℝ} (h : |t| < 1) : 0 < bump t := by
  have h2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 h
  exact div_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by norm_num))

/-- The bump is even. -/
theorem bump_neg (t : ℝ) : bump (-t) = bump t := by simp [bump]

/-- The value at the two crossing parameters is `1`. -/
theorem bump_half : bump (1 / 2) = 1 := by
  have h : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
  rw [bump, h, div_self]
  exact (expNegInvGlue.pos_of_pos (by norm_num)).ne'

/-- The bump takes a positive value at two parameters only if they agree up to sign. -/
theorem eq_or_eq_neg_of_bump_eq {s t : ℝ} (h : bump s = bump t) (hs : |s| < 1) :
    s = t ∨ s = -t := by
  have hp := bump_pos hs
  have ht : |t| < 1 := by
    by_contra hc
    rw [h, bump_eq_zero (not_lt.1 hc)] at hp
    exact lt_irrefl _ hp
  have hs2 : 0 < 1 - s ^ 2 := by have := (sq_lt_one_iff_abs_lt_one s).2 hs; linarith
  have ht2 : 0 < 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  have hd : (expNegInvGlue (3 / 4) : ℝ) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  have h1 : expNegInvGlue (1 - s ^ 2) = expNegInvGlue (1 - t ^ 2) := by
    have := h
    rw [bump, bump, div_eq_div_iff hd hd] at this
    exact mul_right_cancel₀ hd this
  rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 hs2), if_neg (not_le.2 ht2)] at h1
  have h2 : s ^ 2 = t ^ 2 := by
    have := inv_inj.1 (neg_inj.1 (Real.exp_injective h1))
    linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

/-- The derivative of the bump inside `(-1, 1)`. -/
theorem deriv_bump {t : ℝ} (h : |t| < 1) :
    deriv bump t = -(2 * t * bump t) / (1 - t ^ 2) ^ 2 := by
  have h2 : 0 < 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 h; linarith
  have hopen : {x : ℝ | 0 < 1 - x ^ 2} ∈ nhds t :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
  have heq : bump =ᶠ[nhds t]
      fun x => Real.exp (-(1 - x ^ 2)⁻¹) / expNegInvGlue (3 / 4) := by
    filter_upwards [hopen] with x hx
    have hx' : 0 < 1 - x ^ 2 := hx
    simp [bump, expNegInvGlue, not_le.2 hx']
  have hb : bump t = Real.exp (-(1 - t ^ 2)⁻¹) / expNegInvGlue (3 / 4) := heq.eq_of_nhds
  rw [heq.deriv_eq, hb]
  have hd : HasDerivAt (fun x => Real.exp (-(1 - x ^ 2)⁻¹) / expNegInvGlue (3 / 4)) _ t :=
    (((((hasDerivAt_id t).pow 2).const_sub (1 : ℝ)).inv h2.ne').neg.exp).div_const _
  rw [hd.deriv]
  simp only [id, Nat.cast_ofNat, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]
  ring

/-- Outside `(-1, 1)` the derivative of the bump vanishes: it is a minimum there. -/
theorem deriv_bump_eq_zero {t : ℝ} (h : 1 ≤ |t|) : deriv bump t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  rw [bump_eq_zero h]
  exact bump_nonneg x

/-- The derivative of the bump at the crossing parameter on the right. -/
theorem deriv_bump_half : deriv bump (1 / 2) = -(16 / 9) := by
  rw [deriv_bump (by norm_num [abs_lt]), bump_half]
  norm_num

/-- The derivative of the bump at the crossing parameter on the left. -/
theorem deriv_bump_neg_half : deriv bump (-(1 / 2)) = 16 / 9 := by
  rw [deriv_bump (by norm_num [abs_lt]), bump_neg, bump_half]
  norm_num

/-- The bump is larger than `1` at `0`. -/
theorem one_lt_bump_zero : 1 < bump 0 := by
  have h : (0 : ℝ) < 3 / 4 := by norm_num
  rw [bump, one_lt_div (expNegInvGlue.pos_of_pos h), expNegInvGlue, expNegInvGlue,
    if_neg (not_le.2 h), if_neg (by norm_num : ¬ (1 : ℝ) - 0 ^ 2 ≤ 0), Real.exp_lt_exp]
  norm_num

/-- The bump is a local extremum only at `0` inside `(-1, 1)`. -/
theorem eq_zero_of_deriv_bump_eq_zero {t : ℝ} (h : |t| < 1) (hd : deriv bump t = 0) : t = 0 := by
  have h2 : 0 < 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 h; linarith
  rw [deriv_bump h, div_eq_zero_iff] at hd
  rcases hd with hd | hd
  · rw [neg_eq_zero, mul_eq_zero] at hd
    rcases hd with hd | hd
    · linarith
    · exact absurd hd (bump_pos h).ne'
  · exact absurd hd (pow_ne_zero 2 h2.ne')

/-- The kinked curve with parameters `a` (size of the loop), `e` (side) and `c` (height). -/
noncomputable def curve (a e c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t * (1 - a * bump t), a * e * bump t, c * (t * bump t)]

/-- The velocity of the kinked curve. -/
noncomputable def velocity (a e c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - a * bump t - t * (a * deriv bump t), a * e * deriv bump t,
    c * (bump t + t * deriv bump t)]

/-- The kinked curve is smooth, jointly in its parameters. -/
theorem contDiff_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a e c t : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (he : ContDiff ℝ ∞ e) (hc : ContDiff ℝ ∞ c) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => curve (a x) (e x) (c x) (t x) := by
  have hb := contDiff_bump.comp ht
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i
  · exact ht.mul (contDiff_const.sub (ha.mul hb))
  · exact (ha.mul he).mul hb
  · exact hc.mul (ht.mul hb)

/-- The kinked curve has the velocity `velocity`. -/
theorem hasDerivAt_curve (a e c t : ℝ) : HasDerivAt (curve a e c) (velocity a e c t) t := by
  have hb : HasDerivAt bump (deriv bump t) t :=
    ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
  have h : HasDerivAt (fun x => ![x * (1 - a * bump x), a * e * bump x, c * (x * bump x)])
      ![1 - a * bump t - t * (a * deriv bump t), a * e * deriv bump t,
        c * (bump t + t * deriv bump t)] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hasDerivAt_id t).mul ((hb.const_mul a).const_sub 1)).congr_deriv (by simp; ring)
    · exact hb.const_mul (a * e)
    · exact (((hasDerivAt_id t).mul hb).const_mul c).congr_deriv (by simp)
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h

/-- Outside `[-1, 1]` the kinked curve runs along the first axis. -/
theorem curve_eq_axis (a e c : ℝ) {t : ℝ} (h : 1 ≤ |t|) : curve a e c t = !₂[t, 0, 0] := by
  simp [curve, bump_eq_zero h]

/-- The first two velocities vanish together only at the top of a flat loop. -/
theorem velocity_ne_zero {a e c : ℝ} (he : e ≠ 0) (h : a * bump 0 ≠ 1 ∨ c ≠ 0) (t : ℝ) :
    velocity a e c t ≠ 0 := by
  intro hv
  have h0 : (velocity a e c t) 0 = 0 := by rw [hv]; rfl
  have h1 : (velocity a e c t) 1 = 0 := by rw [hv]; rfl
  have h2 : (velocity a e c t) 2 = 0 := by rw [hv]; rfl
  simp [velocity] at h0 h1 h2
  by_cases ha : a = 0
  · simp [ha] at h0
  · have hd : deriv bump t = 0 := by tauto
    rw [hd] at h0 h2
    rcases lt_or_ge |t| 1 with hlt | hge
    · obtain rfl := eq_zero_of_deriv_bump_eq_zero hlt hd
      rcases h with h | h
      · exact h (by linarith)
      · rcases h2 with h2 | h2
        · exact h h2
        · exact (bump_pos hlt).ne' (by linarith)
    · simp [bump_eq_zero hge] at h0

/-- Two parameters of the kinked curve with the same first two coordinates are equal or opposite,
and if they are opposite, different, and `a ≠ 0`, they lie where `a * bump = 1`. -/
theorem eq_or_crossing {a e c s t : ℝ} (he : e ≠ 0)
    (h0 : curve a e c s 0 = curve a e c t 0) (h1 : curve a e c s 1 = curve a e c t 1) :
    s = t ∨ (s = -t ∧ |s| < 1 ∧ a * bump s = 1) := by
  simp [curve] at h0 h1
  by_cases ha : a = 0
  · left
    simpa [ha] using h0
  have hb : bump s = bump t := by tauto
  rcases lt_or_ge |s| 1 with hs | hs
  · rcases eq_or_eq_neg_of_bump_eq hb hs with h | h
    · exact Or.inl h
    · rw [hb] at h0 ⊢
      rw [h] at h0
      by_cases ht : t = 0
      · left; rw [h, ht]; simp
      · refine Or.inr ⟨h, h ▸ hs, ?_⟩
        have : t * (1 - a * bump t) = 0 := by linarith
        rcases mul_eq_zero.1 this with h3 | h3
        · exact absurd h3 ht
        · linarith
  · rw [bump_eq_zero hs] at hb h0
    rw [← hb] at h0
    left
    simpa using h0

/-- The kinked curve is injective if the two branches over the crossing have different
heights. -/
theorem curve_injective {a e c : ℝ} (he : e ≠ 0) (h : a = 0 ∨ c ≠ 0) :
    Function.Injective (curve a e c) := by
  intro s t hst
  rcases eq_or_crossing he (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst)
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst) with h' | ⟨h', hs, hb⟩
  · exact h'
  · rcases h with rfl | hc
    · simp at hb
    · have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
      have ht : |-t| < 1 := h' ▸ hs
      rw [abs_neg] at ht
      simp [curve, h', bump_neg] at h2
      have h3 : t * bump t = 0 := mul_left_cancel₀ hc (by linarith)
      rcases mul_eq_zero.1 h3 with h3 | h3
      · rw [h', h3]; simp
      · exact absurd h3 (bump_pos ht).ne'

end Knot.LongKnot.Kink
