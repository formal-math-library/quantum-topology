/-
A bend of the model that makes the vertical fields of the two discs tangent to the sphere.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Model

/-!
# The bend

The bend scales the plane by a factor which is `1` on the two discs and near the tube.  Its
differential there undoes the shift along the discs which makes a vector of the line tangent to
the unit sphere at the rims.

## Main definitions and results

* `Lasagna.TwistModel.cutBend`, `Lasagna.TwistModel.bendSlice`: the bend.
* `Lasagna.TwistModel.injective_cutBend`, `Lasagna.TwistModel.bendDiff_eq_zero`: it is an
  injective immersion.
* `Lasagna.TwistModel.modelFn_bendSlice`: it keeps the functions of the model.
* `Lasagna.TwistModel.fderiv_cutBend_of_fixed`: its differential on the discs and near the tube.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The factor at squared radius `u` and place `x`. -/
def bendFactor (u x : ℝ) : ℝ := 1 + 32 / 55 * rise (3 / 10) (1 / 2) u * (x ^ 2 - 9 / 64)

/-- The bend of the model. -/
def cutBend (p : ℂ × ℂ) : ℂ × ℂ := (bendFactor (‖p.1‖ ^ 2) p.2.re • p.1, p.2)

/-- The bend on the slice. -/
def bendSlice (y : Slice) : Slice := (bendFactor (‖y.1‖ ^ 2) y.2 • y.1, y.2)

theorem cutBend_lift (y : Slice) : cutBend (lift y) = lift (bendSlice y) := by
  simp [cutBend, bendSlice, lift_apply]

theorem bendFactor_bounds (u x : ℝ) :
    101 / 110 ≤ bendFactor u x ∧ (x ^ 2 ≤ 9 / 64 → bendFactor u x ≤ 1) := by
  obtain ⟨h0, h1⟩ := rise_mem_Icc (a := 3 / 10) (w := 1 / 2) (u := u)
  unfold bendFactor
  constructor
  · nlinarith [mul_nonneg h0 (sq_nonneg x)]
  · intro hx
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hx)]

theorem contDiff_cutBend : ContDiff ℝ ∞ cutBend := by
  have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  exact ((contDiff_const.add ((contDiff_const.mul (contDiff_rise.comp
    ((contDiff_norm_sq ℝ).comp contDiff_fst))).mul ((hx.pow 2).sub contDiff_const))).smul
      contDiff_fst).prodMk contDiff_snd

/-- On the discs and near the tube nothing moves. -/
theorem bendSlice_eq_self {y : Slice} (h : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10) :
    bendSlice y = y := by
  have e : bendFactor (‖y.1‖ ^ 2) y.2 = 1 := by
    rcases h with h | h
    · rw [bendFactor, h]; ring
    · rw [bendFactor, rise_eq_zero (by norm_num) h]; ring
  simp [bendSlice, e]

/-- The radius grows along each ray. -/
theorem bendSpeed_pos (r x : ℝ) :
    0 < bendFactor (r ^ 2) x +
      2 * r ^ 2 * (32 / 55 * deriv (rise (3 / 10) (1 / 2)) (r ^ 2) * (x ^ 2 - 9 / 64)) := by
  set u := r ^ 2 with hu
  set D := deriv (rise (3 / 10) (1 / 2)) u with hD
  obtain ⟨h0, h1⟩ := rise_mem_Icc (a := 3 / 10) (w := 1 / 2) (u := u)
  have hD0 : 0 ≤ D := deriv_rise_nonneg (by norm_num)
  have hD4 : D ≤ 4 := by
    rw [hD, deriv_rise]
    have := Real.deriv_smoothTransition_le_two ((u - 3 / 10) / (1 / 2))
    linarith
  have hu0 : 0 ≤ u := sq_nonneg r
  have hb : u * D ≤ 32 / 10 := by
    rcases le_or_gt u (8 / 10) with h | h
    · nlinarith
    · have : D = 0 := by
        have e : rise (3 / 10) (1 / 2) =ᶠ[𝓝 u] fun _ => 1 :=
          eventually_of_mem (Ioi_mem_nhds h) fun v hv =>
            rise_eq_one (by norm_num) (by linarith [show (8 / 10 : ℝ) < v from hv])
        rw [hD, e.deriv_eq, deriv_const]
      rw [this]
      norm_num
  rw [bendFactor]
  rcases le_or_gt (x ^ 2) (9 / 64) with hx | hx
  · nlinarith [sq_nonneg x, mul_nonneg (mul_nonneg hu0 hD0) (sq_nonneg x),
      mul_nonneg h0 (sq_nonneg x)]
  · nlinarith [mul_nonneg (mul_nonneg hu0 hD0) (sub_nonneg.2 hx.le),
      mul_nonneg h0 (sub_nonneg.2 hx.le)]

theorem injective_cutBend : Injective cutBend := by
  intro p q h
  have h2 : p.2 = q.2 := (congrArg Prod.snd h :)
  have h1 : bendFactor (‖p.1‖ ^ 2) p.2.re • p.1 = bendFactor (‖q.1‖ ^ 2) p.2.re • q.1 := by
    rw [show bendFactor (‖p.1‖ ^ 2) p.2.re • p.1 = _ from congrArg Prod.fst h, h2]
    rfl
  set x := p.2.re
  have hmono : StrictMono fun r : ℝ => r * bendFactor (r ^ 2) x := by
    refine strictMono_of_deriv_pos fun r => ?_
    have hd : HasDerivAt (fun r : ℝ => r * bendFactor (r ^ 2) x) _ r :=
      (hasDerivAt_id r).mul ((((((contDiff_rise (a := 3 / 10) (w := 1 / 2)).differentiable
        (by simp) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)).const_mul
          (32 / 55 : ℝ)).mul_const
          (x ^ 2 - 9 / 64)).const_add 1)
    rw [hd.deriv]
    refine lt_of_lt_of_eq (bendSpeed_pos r x) ?_
    simp only [id_eq, bendFactor]
    norm_num
    ring
  have hpos : ∀ z : ℂ, ‖bendFactor (‖z‖ ^ 2) x • z‖ = ‖z‖ * bendFactor (‖z‖ ^ 2) x := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [(bendFactor_bounds (‖z‖ ^ 2) x).1]), mul_comm]
  have hn : ‖p.1‖ = ‖q.1‖ := hmono.injective (by
    show ‖p.1‖ * _ = ‖q.1‖ * _
    rw [← hpos, ← hpos, h1])
  rw [hn] at h1
  exact Prod.ext (smul_right_injective ℂ
    (show bendFactor (‖q.1‖ ^ 2) x ≠ 0 by linarith [(bendFactor_bounds (‖q.1‖ ^ 2) x).1]) h1) h2

/-- The differential of the bend, as a function of the vector. -/
def bendDiff (p X : ℂ × ℂ) : ℂ × ℂ :=
  (bendFactor (‖p.1‖ ^ 2) p.2.re • X.1 +
    (32 / 55 * deriv (rise (3 / 10) (1 / 2)) (‖p.1‖ ^ 2) * (p.2.re ^ 2 - 9 / 64) *
        (2 * inner ℝ p.1 X.1) +
      64 / 55 * rise (3 / 10) (1 / 2) (‖p.1‖ ^ 2) * p.2.re * X.2.re) • p.1, X.2)

theorem fderiv_cutBend (p X : ℂ × ℂ) : fderiv ℝ cutBend p X = bendDiff p X := by
  have hu : HasFDerivAt (fun y : ℂ × ℂ => ‖y.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt).comp p hasFDerivAt_fst
  have hx : HasFDerivAt (fun y : ℂ × ℂ => y.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have hρ := ((contDiff_rise (a := 3 / 10) (w := 1 / 2)).differentiable (by simp)
    (‖p.1‖ ^ 2)).hasDerivAt.comp_hasFDerivAt p hu
  have h : HasFDerivAt cutBend _ p :=
    ((((hρ.const_mul (32 / 55 : ℝ)).mul ((hx.pow 2).sub_const (9 / 64))).const_add 1).smul
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [h.fderiv, bendDiff]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, comp_apply, smul_eq_mul,
    nsmul_eq_mul, Complex.reCLM_apply, bendFactor]
  refine Prod.ext ?_ rfl
  simp only
  congr 2
  norm_num
  ring

/-- The differential is injective. -/
theorem bendDiff_eq_zero {p X : ℂ × ℂ} (h : bendDiff p X = 0) : X = 0 := by
  have h2 : X.2 = 0 := congrArg Prod.snd h
  have h1 := congrArg Prod.fst h
  simp only [bendDiff, h2, Complex.zero_re, mul_zero, add_zero, Prod.fst_zero] at h1
  refine Prod.ext ?_ h2
  set g := bendFactor (‖p.1‖ ^ 2) p.2.re with hg
  set K := 32 / 55 * deriv (rise (3 / 10) (1 / 2)) (‖p.1‖ ^ 2) * (p.2.re ^ 2 - 9 / 64)
  have hg0 : 101 / 110 ≤ g := (bendFactor_bounds _ _).1
  have hin : (g + 2 * ‖p.1‖ ^ 2 * K) * inner ℝ p.1 X.1 = 0 := by
    have := congrArg (fun z => inner ℝ p.1 z) h1
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at this
    linear_combination this
  have hin0 : inner ℝ p.1 X.1 = (0 : ℝ) :=
    (mul_eq_zero.1 hin).resolve_left (bendSpeed_pos ‖p.1‖ p.2.re).ne'
  rw [hin0, mul_zero, mul_zero, zero_smul, add_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_left (by linarith)

/-- In the closed ball the bend stays strictly inside the chart. -/
theorem norm_cutBend_lt {p : ℂ × ℂ} (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1) : ‖(cutBend p).1‖ < 1 := by
  set u := ‖p.1‖ ^ 2 with hu
  set x := p.2.re
  have hxu : x ^ 2 + u ≤ 1 := by
    have := Complex.abs_re_le_norm p.2
    have : x ^ 2 ≤ ‖p.2‖ ^ 2 := by rw [← sq_abs x]; gcongr
    linarith
  obtain ⟨hg0, hg1⟩ := bendFactor_bounds u x
  have hn : ‖(cutBend p).1‖ ^ 2 = u * bendFactor u x ^ 2 := by
    show ‖bendFactor u x • p.1‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu]
    ring
  suffices h : u * bendFactor u x ^ 2 < 1 by nlinarith [norm_nonneg (cutBend p).1]
  obtain ⟨r0, r1⟩ := rise_mem_Icc (a := 3 / 10) (w := 1 / 2) (u := u)
  have hu0 : 0 ≤ u := sq_nonneg _
  rcases le_or_gt (x ^ 2) (9 / 64) with hx | hx
  · rcases lt_or_ge u 1 with h | h
    · nlinarith [hg1 hx, mul_le_mul (hg1 hx) (hg1 hx) (by linarith) zero_le_one]
    · have hu1 : u = 1 := by nlinarith [sq_nonneg x]
      have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg x]
      rw [hu1, bendFactor, hx0, rise_eq_one (by norm_num) (by norm_num)]
      norm_num
  · have hg : bendFactor u x ≤ 3 / 2 - 32 / 55 * u := by
      unfold bendFactor
      nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hx.le) r1]
    have hu2 : u ≤ 55 / 64 := by linarith
    have : u * bendFactor u x ^ 2 ≤ u * (3 / 2 - 32 / 55 * u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hg 2) hu0
    have : u * (3 / 2 - 32 / 55 * u) ^ 2 ≤ 55 / 64 := by
      nlinarith [mul_nonneg hu0 (sq_nonneg (u - 55 / 64)), sq_nonneg (u - 55 / 64)]
    linarith

/-- The functions of the model do not see the bend. -/
theorem modelFn_bendSlice (R : ℝ → ℝ) (τ : ℝ) (y : Slice) :
    modelFn R τ (bendSlice y) = modelFn R τ y := by
  rcases le_or_gt (‖y.1‖ ^ 2) (3 / 10) with h | h
  · rw [bendSlice_eq_self (Or.inr h)]
  · have hg := (bendFactor_bounds (‖y.1‖ ^ 2) y.2).1
    have h2 : 1 / 4 ≤ ‖(bendSlice y).1‖ ^ 2 := by
      show 1 / 4 ≤ ‖bendFactor (‖y.1‖ ^ 2) y.2 • y.1‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [pow_le_pow_left₀ (by norm_num) hg 2]
    rw [modelFn, modelFn, capFun, capFun, rise_eq_zero (by norm_num) (by linarith),
      rise_eq_zero (by norm_num) (by linarith)]
    simp [bendSlice]

/-- **The differential on the discs and near the tube** is a shear along the radius. -/
theorem fderiv_cutBend_of_fixed {y : Slice} (h : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10)
    (X : ℂ × ℂ) : fderiv ℝ cutBend (lift y) X =
      (X.1 + (64 / 55 * rise (3 / 10) (1 / 2) (‖y.1‖ ^ 2) * y.2 * X.2.re) • y.1, X.2) := by
  rw [fderiv_cutBend, bendDiff]
  simp only [lift_apply, Complex.ofReal_re]
  rcases h with h | h
  · rw [bendFactor, h]
    simp
  · have e : rise (3 / 10) (1 / 2) (‖y.1‖ ^ 2) = 0 := rise_eq_zero (by norm_num) h
    have hd : deriv (rise (3 / 10) (1 / 2)) (‖y.1‖ ^ 2) = 0 :=
      (show IsLocalMin (rise (3 / 10) (1 / 2)) (‖y.1‖ ^ 2) from
        Eventually.of_forall fun v => by rw [e]; exact rise_mem_Icc.1).deriv_eq_zero
    rw [bendFactor, e, hd]
    simp

end Lasagna.TwistModel

end
