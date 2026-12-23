import Canon.Lemmas.GaussDiagram.Formula.KinkCurve
import Canon.Knot.TripleProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Families of kinked curves

The kinked curves of height `c` as `c` varies: they cross themselves only for `c = 0`, at the
parameters `±1/2`, where the two velocities and the direction of lifting form a positive basis.
A second family has in addition a bump that runs off to infinity as `c` tends to `0`.
-/

open scoped ContDiff

namespace Knot.LongKnot.Kink

/-- The parameters `1/2` and `-1/2` of the two branches of a kink. -/
noncomputable def branchParam (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- The kinked curves meet themselves only at `±1/2`, for height `0`. -/
theorem curve_eq_iff (c s t : ℝ) :
    curve 1 1 c s = curve 1 1 c t ↔
      s = t ∨ ∃ b : Bool, c = 0 ∧ s = branchParam b ∧ t = branchParam !b := by
  constructor
  · intro h
    by_cases hc : c = 0
    · rcases eq_or_crossing one_ne_zero (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
          (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h) with h' | ⟨h', hs, hb⟩
      · exact Or.inl h'
      · rw [one_mul] at hb
        rcases eq_or_eq_neg_of_bump_eq (hb.trans bump_half.symm) hs with h2 | h2
        · exact Or.inr ⟨true, hc, by simp [branchParam, h2],
            by rw [h2] at h'; simp [branchParam]; linarith⟩
        · exact Or.inr ⟨false, hc, by simp [branchParam, h2],
            by rw [h2] at h'; simp [branchParam]; linarith⟩
    · exact Or.inl (curve_injective one_ne_zero (Or.inr hc) h)
  · rintro (rfl | ⟨b, rfl, rfl, rfl⟩)
    · rfl
    · have e : curve 1 1 0 (1 / 2) = curve 1 1 0 (-(1 / 2)) := by
        rw [curve, curve, bump_neg, bump_half]
        norm_num
      cases b
      · exact e.symm
      · exact e

/-- The two branch parameters are different. -/
theorem branchParam_injective : Function.Injective branchParam := fun b b' h => by
  cases b <;> cases b' <;> first | rfl | norm_num [branchParam] at h

/-- The velocity of a kinked curve with loop size `1` vanishes nowhere. -/
theorem deriv_curve_ne_zero (c t : ℝ) : deriv (curve 1 1 c) t ≠ 0 := by
  rw [(hasDerivAt_curve 1 1 c t).deriv]
  exact velocity_ne_zero one_ne_zero (Or.inl (by simpa using one_lt_bump_zero.ne')) t

/-- The two branches of the flat kink cross transversally. -/
theorem linearIndependent_velocity : LinearIndependent ℝ
    ![deriv (curve 1 1 0) (branchParam true), deriv (curve 1 1 0) (branchParam false)] := by
  simp only [branchParam, ↓reduceIte, Bool.false_eq_true]
  rw [(hasDerivAt_curve 1 1 0 (1 / 2)).deriv, (hasDerivAt_curve 1 1 0 (-(1 / 2))).deriv,
    velocity, velocity, deriv_bump_half, deriv_bump_neg_half, bump_neg, bump_half,
    LinearIndependent.pair_iff]
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- As the height grows, a point of the kinked curve moves vertically. -/
theorem deriv_height_curve (t : ℝ) :
    deriv (fun a => curve 1 1 a t) 0 = !₂[0, 0, t * bump t] := by
  have hd : HasDerivAt (fun a : ℝ => ![t * (1 - 1 * bump t), 1 * 1 * bump t, a * (t * bump t)])
      ![0, 0, t * bump t] 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact ((hasDerivAt_id (0 : ℝ)).mul_const (t * bump t)).congr_deriv (one_mul _)
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 hd).deriv

/-- Lifting the second branch of the flat kink gives a positive crossing. -/
theorem tripleProduct_pos : 0 < tripleProduct (deriv (curve 1 1 0) (branchParam true))
    (deriv (curve 1 1 0) (branchParam false))
    (deriv (fun a => curve 1 1 a (branchParam true)) 0 -
      deriv (fun a => curve 1 1 a (branchParam false)) 0) := by
  have hb : bump (-(1 / 2)) = 1 := by rw [bump_neg, bump_half]
  simp only [branchParam, ↓reduceIte, Bool.false_eq_true]
  rw [deriv_height_curve, deriv_height_curve, (hasDerivAt_curve 1 1 0 _).deriv,
    (hasDerivAt_curve 1 1 0 _).deriv, velocity, velocity, deriv_bump_half, deriv_bump_neg_half,
    hb, bump_half, tripleProduct, Matrix.det_fin_three]
  simp
  norm_num

/-- Along the line the branch at `-1/2` comes first. -/
theorem branchParam_false_lt_true : branchParam false < branchParam true := by
  norm_num [branchParam]

/-- With the branch at `-1/2` named first the crossing is again positive: exchanging the two
branches reverses both the velocities and the direction of lifting. -/
theorem tripleProduct_pos_firstPassage : 0 < tripleProduct (deriv (curve 1 1 0) (branchParam false))
    (deriv (curve 1 1 0) (branchParam true))
    (deriv (fun a => curve 1 1 a (branchParam false)) 0 -
      deriv (fun a => curve 1 1 a (branchParam true)) 0) := by
  have h := tripleProduct_pos
  simp only [tripleProduct, Matrix.det_fin_three, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply] at h ⊢
  linarith

/-- A number of absolute value at most `1/2` that is `0` only at `0`. -/
noncomputable def slope (c : ℝ) : ℝ := c / (1 + c ^ 2)

/-- The kinked curve of height `c` with a bump sideways around the parameter `4 / slope c`. -/
noncomputable def escapingKink (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  curve 1 1 c t + bump (slope c * t - 4) • !₂[0, 1, 0]

/-- The slope is small. -/
theorem abs_slope_le (c : ℝ) : |slope c| ≤ 1 / 2 := by
  have h : 0 < 1 + c ^ 2 := by positivity
  rw [slope, abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [sq_nonneg (|c| - 1), sq_abs c]

/-- Near the kink the travelling bump vanishes. -/
theorem bump_slope_eq_zero (c : ℝ) {t : ℝ} (ht : |t| < 6) : bump (slope c * t - 4) = 0 := by
  refine bump_eq_zero (le_abs.2 (Or.inr ?_))
  have h := mul_le_mul (abs_slope_le c) ht.le (abs_nonneg t) (by norm_num)
  rw [← abs_mul] at h
  linarith [le_abs_self (slope c * t)]

/-- Near the kink the family is the family of kinked curves. -/
theorem escapingKink_eq_curve (c : ℝ) {t : ℝ} (ht : |t| < 6) :
    escapingKink c t = curve 1 1 c t := by
  simp [escapingKink, bump_slope_eq_zero c ht]

/-- For height `0` there is no travelling bump. -/
theorem escapingKink_zero : escapingKink 0 = curve 1 1 0 := by
  funext t
  simp [escapingKink, slope, bump_eq_zero (show (1 : ℝ) ≤ |-4| by norm_num)]

/-- The family is smooth, jointly in the height and the parameter. -/
theorem contDiff_escapingKink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c t : E → ℝ}
    (hc : ContDiff ℝ ∞ c) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => escapingKink (c x) (t x) :=
  (contDiff_curve contDiff_const contDiff_const hc ht).add
    ((contDiff_bump.comp (((hc.div (contDiff_const.add (hc.pow 2)) fun x => by positivity).mul
      ht).sub contDiff_const)).smul contDiff_const)

/-- The velocity of the curves of the family vanishes nowhere. -/
theorem deriv_escapingKink_ne_zero (c t : ℝ) : deriv (escapingKink c) t ≠ 0 := by
  have hg : HasDerivAt (fun x => bump (slope c * x - 4))
      (deriv bump (slope c * t - 4) * slope c) t :=
    (((contDiff_bump.differentiable (by simp)) _).hasDerivAt).comp t
      ((((hasDerivAt_id t).const_mul (slope c)).sub_const 4).congr_deriv (mul_one _))
  have h : HasDerivAt (escapingKink c) _ t :=
    (hasDerivAt_curve 1 1 c t).add (hg.smul_const !₂[0, 1, 0])
  rw [h.deriv]
  intro e
  rcases lt_or_ge |t| 1 with ht | ht
  · have h0 : deriv bump (slope c * t - 4) = 0 := by
      refine deriv_bump_eq_zero (le_abs.2 (Or.inr ?_))
      have h' := mul_le_mul (abs_slope_le c) ht.le (abs_nonneg t) (by norm_num)
      rw [← abs_mul] at h'
      linarith [le_abs_self (slope c * t)]
    rw [h0] at e
    simp at e
    exact velocity_ne_zero one_ne_zero (Or.inl (by simpa using one_lt_bump_zero.ne')) t e
  · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    simp [velocity, bump_eq_zero ht, deriv_bump_eq_zero ht] at e0

/-- The bump is less than `2`. -/
theorem bump_lt_two (t : ℝ) : bump t < 2 := by
  have h : (0 : ℝ) < 3 / 4 := by norm_num
  have hpos := expNegInvGlue.pos_of_pos h
  have h1 : expNegInvGlue (1 - t ^ 2) ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by linarith [sq_nonneg t])
  have h2 : expNegInvGlue 1 < 2 * expNegInvGlue (3 / 4) := by
    rw [expNegInvGlue, expNegInvGlue, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0), if_neg (not_le.2 h),
      show (-(1 : ℝ)⁻¹) = 1 / 3 + -(3 / 4 : ℝ)⁻¹ by norm_num, Real.exp_add]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    have h3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, sq_nonneg (Real.exp (1 / 3) - 2), Real.exp_pos (1 / 3 : ℝ)]
  rw [bump, div_lt_iff₀ hpos]
  linarith

/-- The curves of the family meet themselves only at `±1/2`, for height `0`. -/
theorem escapingKink_eq_iff (c s t : ℝ) :
    escapingKink c s = escapingKink c t ↔
      s = t ∨ ∃ b : Bool, c = 0 ∧ s = branchParam b ∧ t = branchParam !b := by
  constructor
  · intro h
    have hx : curve 1 1 c s 0 = curve 1 1 c t 0 := by
      simpa [escapingKink] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have far : ∀ p q, 1 ≤ |p| → |q| < 1 → curve 1 1 c p 0 ≠ curve 1 1 c q 0 := by
      intro p q hp hq e
      simp [curve, bump_eq_zero hp] at e
      have h1 : |1 - bump q| ≤ 1 :=
        abs_le.2 ⟨by linarith [bump_lt_two q], by linarith [bump_nonneg q]⟩
      have h2 : |q * (1 - bump q)| ≤ |q| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg q) h1
      rw [← e] at h2
      linarith
    rcases lt_or_ge |s| 1 with hs | hs <;> rcases lt_or_ge |t| 1 with ht | ht
    · rw [escapingKink_eq_curve c (hs.trans (by norm_num)),
        escapingKink_eq_curve c (ht.trans (by norm_num))] at h
      exact (curve_eq_iff c s t).1 h
    · exact absurd hx.symm (far t s ht hs)
    · exact absurd hx (far s t hs ht)
    · left
      simpa [curve, bump_eq_zero hs, bump_eq_zero ht] using hx
  · rintro (rfl | ⟨b, rfl, h⟩)
    · rfl
    · rw [escapingKink_zero]
      exact (curve_eq_iff 0 s t).2 (Or.inr ⟨b, rfl, h⟩)

end Knot.LongKnot.Kink
