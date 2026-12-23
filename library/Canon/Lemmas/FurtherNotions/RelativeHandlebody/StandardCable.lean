/-
The legs on the feet of a standard handle, as a cable that runs through the handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.CableChart
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Standard cables

The vertical legs on the two feet of a standard handle form a cable that runs through the handle
(`FurtherNotions.RelativeHandlebody.Region.IsCable`), provided that the columns above the feet, or below
them for a handle on the ceiling, are free of other feet.

## Main definitions

* `FurtherNotions.RelativeHandlebody.cableHeight`: the height above the foot of the points of the cable.
* `FurtherNotions.RelativeHandlebody.cableRay`: the cable in the coordinates of the foot.

## Main results

* `FurtherNotions.RelativeHandlebody.isCable_standardFoot`: the standard cable is a cable.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Spreading legs -/

/-- The function `spread` is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread := by
  have h : ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition (8 * z - 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul ((contDiff_const.mul contDiff_id).div_const 3)).add h

/-- Up to `1 / 4` the function `spread` is linear with slope `8 / 3`. -/
theorem spread_of_le {z : ℝ} (h : z ≤ 1 / 4) : spread z = 8 * z / 3 := by
  rw [spread, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From `3 / 8` on the function `spread` is constant with value `1`. -/
theorem spread_of_ge {z : ℝ} (h : 3 / 8 ≤ z) : spread z = 1 := by
  rw [spread, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The function `spread` is monotone. -/
theorem monotone_spread : Monotone spread := by
  intro z z' h
  rcases le_total (3 / 8) z' with h' | h'
  · rw [spread_of_ge h']
    rcases le_total (3 / 8) z with h1 | h1
    · rw [spread_of_ge h1]
    · have h2 := Real.smoothTransition.le_one (8 * z - 2)
      have h3 := Real.smoothTransition.nonneg (8 * z - 2)
      rw [spread]
      nlinarith
  · have h2 := Real.smoothTransition.le_one (8 * z' - 2)
    have h3 := Real.smoothTransition.nonneg (8 * z - 2)
    have h4 : Real.smoothTransition (8 * z - 2) ≤ Real.smoothTransition (8 * z' - 2) :=
      Real.smoothTransition.monotone (by linarith)
    rw [spread, spread]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : 0 ≤ 1 - 8 * z / 3),
      mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ 8 * z' / 3 - 8 * z / 3)]

/-- The function `spread` is at most `1`. -/
theorem spread_le_one (z : ℝ) : spread z ≤ 1 :=
  (monotone_spread (le_max_left z (3 / 8))).trans_eq (spread_of_ge (le_max_right _ _))

/-- The function `spread` is positive on positive numbers. -/
theorem spread_pos {z : ℝ} (h : 0 < z) : 0 < spread z := by
  refine lt_of_lt_of_le ?_ (monotone_spread (min_le_left z (1 / 4)))
  rw [spread_of_le (min_le_right _ _)]
  have := lt_min h (by norm_num : (0 : ℝ) < 1 / 4)
  positivity

/-! ### The height of the points of a cable -/

/-- The length of the vector `(8 x / 3, 8 y / 3, 1)`. -/
def coneLength (x : ℝ × ℝ) : ℝ :=
  √(1 + 64 / 9 * (x.1 ^ 2 + x.2 ^ 2))

/-- The vector `(8 x / 3, 8 y / 3, 1)` has length at least `1`. -/
theorem one_le_coneLength (x : ℝ × ℝ) : 1 ≤ coneLength x := by
  rw [coneLength, Real.one_le_sqrt]
  linarith [sq_nonneg x.1, sq_nonneg x.2]

/-- The square of the length of `(8 x / 3, 8 y / 3, 1)`. -/
theorem sq_coneLength (x : ℝ × ℝ) : coneLength x ^ 2 = 1 + 64 / 9 * (x.1 ^ 2 + x.2 ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- The length of `(8 x / 3, 8 y / 3, 1)` is a smooth function of `(x, y)`. -/
theorem contDiff_coneLength : ContDiff ℝ ∞ coneLength :=
  (contDiff_const.add (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).sqrt
    fun x => by positivity

/-- The height above the foot of the points of a cable.  Near the foot, for `|t| < 1`, the points
with the parameters `t` and `-t` correspond to each other under the inversion in the boundary of the
foot; for `6 / 5 ≤ t` the height is `t - 3 / 4`. -/
def cableHeight (q : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - Real.smoothTransition (5 * q.2 - 5)) * (2 ^ q.2 / (8 * coneLength q.1)) +
    Real.smoothTransition (5 * q.2 - 5) * (q.2 - 3 / 4)

variable {x : ℝ × ℝ} {t : ℝ} {q : (ℝ × ℝ) × ℝ}

/-- For the parameters `t ≤ 1` the height is `2 ^ t`, divided by a number that depends on `(x, y)`
alone. -/
theorem cableHeight_of_le (h : q.2 ≤ 1) : cableHeight q = 2 ^ q.2 / (8 * coneLength q.1) := by
  rw [cableHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The height of the points with parameter `t ≥ 6 / 5` is `t - 3 / 4`. -/
theorem cableHeight_of_ge (h : 6 / 5 ≤ q.2) : cableHeight q = q.2 - 3 / 4 := by
  rw [cableHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The powers of `2` are a smooth function of the exponent. -/
theorem contDiff_two_rpow : ContDiff ℝ ∞ fun t : ℝ => (2 : ℝ) ^ t :=
  contDiff_const.rpow contDiff_id fun _ => two_ne_zero

/-- The height of the points of a cable is smooth. -/
theorem contDiff_cableHeight : ContDiff ℝ ∞ cableHeight := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => Real.smoothTransition (5 * q.2 - 5) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => 8 * coneLength q.1 :=
    contDiff_const.mul (contDiff_coneLength.comp contDiff_fst)
  have h3 : ∀ q : (ℝ × ℝ) × ℝ, 8 * coneLength q.1 ≠ 0 := fun q => by
    have := one_le_coneLength q.1
    positivity
  exact ((contDiff_const.sub h1).mul ((contDiff_two_rpow.comp contDiff_snd).div h2 h3)).add
    (h1.mul (contDiff_snd.sub contDiff_const))

/-- Every height is attained along a standard cable. -/
theorem exists_cableHeight_eq (x : ℝ × ℝ) {z : ℝ} (hz : 0 < z) : ∃ t, cableHeight (x, t) = z := by
  have hc : Continuous fun t => cableHeight (x, t) :=
    contDiff_cableHeight.continuous.comp (Continuous.prodMk_right x)
  have hN := one_le_coneLength x
  refine mem_range_of_exists_le_of_exists_ge hc ⟨min 1 (Real.logb 2 z), ?_⟩
    ⟨max (6 / 5) (z + 3 / 4), ?_⟩
  · rw [cableHeight_of_le (q := (x, min 1 (Real.logb 2 z))) (min_le_left _ _)]
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    calc (2 : ℝ) ^ min 1 (Real.logb 2 z) ≤ 2 ^ Real.logb 2 z :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_right _ _)
      _ = z := Real.rpow_logb two_pos (by norm_num) hz
  · rw [cableHeight_of_ge (q := (x, max (6 / 5) (z + 3 / 4))) (le_max_left _ _)]
    linarith [le_max_right (6 / 5) (z + 3 / 4)]

/-- Between `1` and `2` the power `2 ^ t` is at most `2 * t`. -/
theorem two_rpow_le (h1 : 1 ≤ t) (h2 : t ≤ 2) : (2 : ℝ) ^ t ≤ 2 * t := by
  have h := (convexOn_rpow_left (b := 2) (by norm_num)).2 (mem_univ 1) (mem_univ 2)
    (by linarith : 0 ≤ 2 - t) (by linarith : 0 ≤ t - 1) (by ring)
  simp only [smul_eq_mul, Real.rpow_one, Real.rpow_two] at h
  calc (2 : ℝ) ^ t = 2 ^ ((2 - t) * 1 + (t - 1) * 2) := by ring_nf
    _ ≤ (2 - t) * 2 + (t - 1) * 2 ^ 2 := h
    _ = 2 * t := by ring

/-- The height of the points of a cable has a positive derivative in the parameter `t`. -/
theorem exists_hasDerivAt_cableHeight (x : ℝ × ℝ) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => cableHeight (x, t)) d t := by
  have hN := one_le_coneLength x
  have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t / (8 * coneLength x))
      (Real.log 2 * 1 * 2 ^ t / (8 * coneLength x)) t :=
    ((hasDerivAt_id t).const_rpow two_pos).div_const _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : 0 < Real.log 2 * 1 * 2 ^ t / (8 * coneLength x) := by positivity
  have hμ : HasDerivAt (fun t : ℝ => Real.smoothTransition (5 * t - 5))
      (deriv (fun t : ℝ => Real.smoothTransition (5 * t - 5)) t) t := by
    refine DifferentiableAt.hasDerivAt ?_
    exact (Real.smoothTransition.contDiffAt.comp t ((contDiffAt_const.mul contDiffAt_id).sub
      contDiffAt_const)).differentiableAt (n := ∞) (by simp)
  set μ' := deriv (fun t : ℝ => Real.smoothTransition (5 * t - 5)) t
  have hμ0 : 0 ≤ μ' := Monotone.deriv_nonneg fun a b h => Real.smoothTransition.monotone (by
    linarith)
  have h2 : HasDerivAt (fun t : ℝ => t - 3 / 4) 1 t := (hasDerivAt_id t).sub_const _
  refine ⟨_, ?_, ((hμ.const_sub 1).mul h1).add (hμ.mul h2)⟩
  have ha := Real.smoothTransition.nonneg (5 * t - 5)
  have hb := Real.smoothTransition.le_one (5 * t - 5)
  have hmain : 0 < (1 - Real.smoothTransition (5 * t - 5)) *
      (Real.log 2 * 1 * 2 ^ t / (8 * coneLength x)) + Real.smoothTransition (5 * t - 5) * 1 := by
    rcases hb.lt_or_eq with hb | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hd1) (by linarith)
    · rw [hb]
      norm_num
  have hrest : 0 ≤ μ' * (t - 3 / 4 - 2 ^ t / (8 * coneLength x)) := by
    rcases lt_or_ge t 1 with h | h
    · have : μ' = 0 := by
        have he : (fun t : ℝ => Real.smoothTransition (5 * t - 5)) =ᶠ[nhds t] fun _ => 0 :=
          (eventually_lt_nhds h).mono fun s hs =>
            Real.smoothTransition.zero_of_nonpos (by linarith)
        exact he.deriv_eq.trans (deriv_const _ _)
      rw [this, zero_mul]
    rcases le_or_gt t 2 with h' | h'
    · refine mul_nonneg hμ0 ?_
      have h3 : (2 : ℝ) ^ t / (8 * coneLength x) ≤ 2 * t / 8 :=
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)).trans
          (div_le_div_of_nonneg_right (two_rpow_le h h') (by norm_num))
      linarith
    · have : μ' = 0 := by
        have he : (fun t : ℝ => Real.smoothTransition (5 * t - 5)) =ᶠ[nhds t] fun _ => 1 :=
          (eventually_gt_nhds h').mono fun s hs =>
            Real.smoothTransition.one_of_one_le (by linarith)
        exact he.deriv_eq.trans (deriv_const _ _)
      rw [this, zero_mul]
  linarith

/-- The height of the points of a cable increases strictly with the parameter `t`. -/
theorem strictMono_cableHeight (x : ℝ × ℝ) : StrictMono fun t => cableHeight (x, t) :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cableHeight x t
    rwa [h.deriv]

/-- The points with parameter `t > -1` lie at positive height. -/
theorem cableHeight_pos (h : -1 < q.2) : 0 < cableHeight q := by
  refine lt_trans (b := cableHeight (q.1, -1)) ?_ (strictMono_cableHeight q.1 h)
  have := one_le_coneLength q.1
  rw [cableHeight_of_le (by norm_num)]
  positivity

/-- The points with parameter `t ≤ 1` have height at most `1 / 4`. -/
theorem cableHeight_le (h : q.2 ≤ 1) : cableHeight q ≤ 1 / 4 := by
  have h1 := one_le_coneLength q.1
  have h2 : (2 : ℝ) ^ q.2 ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h
  rw [Real.rpow_one] at h2
  rw [cableHeight_of_le h, div_le_iff₀ (by positivity)]
  linarith

/-- The value of `spread` at the height of a point with parameter `t ≤ 1`. -/
theorem spread_cableHeight (h : q.2 ≤ 1) :
    spread (cableHeight q) = 2 ^ q.2 / (3 * coneLength q.1) := by
  rw [spread_of_le (cableHeight_le h), cableHeight_of_le h]
  have := one_le_coneLength q.1
  field_simp

/-! ### The cable in the coordinates of the foot -/

/-- The points of a cable in the coordinates of the foot, above it for `σ = 1` and below it for
`σ = -1`. -/
def cableRay (σ : ℝ) (q : (ℝ × ℝ) × ℝ) : Space :=
  !₂[8 * (q.1.1 * spread (cableHeight q)), 8 * (q.1.2 * spread (cableHeight q)),
    8 * (σ * cableHeight q)]

/-- The cable is smooth in the coordinates of the foot. -/
theorem contDiff_cableRay (σ : ℝ) : ContDiff ℝ ∞ (cableRay σ) := by
  have h := contDiff_spread.comp contDiff_cableHeight
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul ((contDiff_fst.comp contDiff_fst).mul h)
  · exact contDiff_const.mul ((contDiff_snd.comp contDiff_fst).mul h)
  · exact contDiff_const.mul (contDiff_const.mul contDiff_cableHeight)

variable {σ : ℝ}

/-- The square of the distance of a point of the cable from the centre of the foot. -/
theorem sq_norm_cableRay (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) : ‖cableRay σ q‖ ^ 2 =
    64 * ((q.1.1 ^ 2 + q.1.2 ^ 2) * spread (cableHeight q) ^ 2 + cableHeight q ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [cableRay, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination 64 * cableHeight q ^ 2 * hσ

/-- The points with parameter `t ≤ 1` have distance `2 ^ t` from the centre of the foot. -/
theorem norm_cableRay_of_le (hσ : σ ^ 2 = 1) (h : q.2 ≤ 1) : ‖cableRay σ q‖ = 2 ^ q.2 := by
  have h1 := one_le_coneLength q.1
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [sq_norm_cableRay hσ, spread_cableHeight h, cableHeight_of_le h]
  have h3 := sq_coneLength q.1
  field_simp
  linear_combination -576 * h3

/-- The distance from the centre of the foot increases strictly with the parameter `t > -1`. -/
theorem norm_cableRay_lt (hσ : σ ^ 2 = 1) {t t' : ℝ} (x : ℝ × ℝ) (h : -1 < t) (h' : t < t') :
    ‖cableRay σ (x, t)‖ < ‖cableRay σ (x, t')‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [sq_norm_cableRay hσ, sq_norm_cableRay hσ]
  have h1 := strictMono_cableHeight x h'
  have h2 := cableHeight_pos (q := (x, t)) h
  have h3 := monotone_spread h1.le
  have h4 := spread_pos h2
  have h5 : (x.1 ^ 2 + x.2 ^ 2) * spread (cableHeight (x, t)) ^ 2 ≤
      (x.1 ^ 2 + x.2 ^ 2) * spread (cableHeight (x, t')) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4.le h3 2) (by positivity)
  have h6 : cableHeight (x, t) ^ 2 < cableHeight (x, t') ^ 2 :=
    pow_lt_pow_left₀ h1 h2.le two_ne_zero
  linarith

/-- A point of the cable has distance less than `2` from the centre of the foot exactly when its
parameter is less than `1`. -/
theorem norm_cableRay_lt_two_iff (hσ : σ ^ 2 = 1) (h : -1 < q.2) :
    ‖cableRay σ q‖ < 2 ↔ q.2 < 1 := by
  have h1 : ‖cableRay σ (q.1, 1)‖ = 2 := by
    rw [norm_cableRay_of_le hσ le_rfl, Real.rpow_one]
  constructor
  · intro h2
    by_contra h3
    rcases (not_lt.1 h3).eq_or_lt with h4 | h4
    · rw [show q = (q.1, 1) from Prod.ext rfl h4.symm, h1] at h2
      exact lt_irrefl _ h2
    · have := norm_cableRay_lt hσ q.1 (by norm_num) h4
      rw [h1] at this
      exact lt_asymm this h2
  · intro h2
    exact (norm_cableRay_lt hσ q.1 h h2).trans_eq h1

/-- The points with parameter `t > -1` have distance more than `1 / 2` from the centre of the foot.
-/
theorem half_lt_norm_cableRay (hσ : σ ^ 2 = 1) (h : -1 < q.2) : 1 / 2 < ‖cableRay σ q‖ := by
  rcases le_or_gt q.2 1 with h1 | h1
  · rw [norm_cableRay_of_le hσ h1]
    calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ < 2 ^ q.2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h
  · have := (norm_cableRay_lt_two_iff hσ h).not.2 (not_lt.2 h1.le)
    linarith [not_lt.1 this]

/-- A point of the cable with parameter `t > -1` lies in the shell between the spheres of radius
`1 / 2` and `2` exactly when its parameter is less than `1`. -/
theorem cableRay_mem_shell_iff (hσ : σ ^ 2 = 1) (h : -1 < q.2) :
    cableRay σ q ∈ shell ↔ q.2 < 1 := by
  rw [← norm_cableRay_lt_two_iff hσ h]
  exact ⟨fun h => h.2, fun h' => ⟨half_lt_norm_cableRay hσ h, h'⟩⟩

/-- The inversion in the boundary of the foot carries the point with parameter `t` to the point
with parameter `-t`. -/
theorem invert_cableRay (hσ : σ ^ 2 = 1) (h1 : -1 < q.2) (h2 : q.2 < 1) :
    invert (cableRay σ q) = cableRay σ (q.1, -q.2) := by
  have hN := one_le_coneLength q.1
  have h4 : (q.1, -q.2).2 ≤ 1 := by
    show -q.2 ≤ 1
    linarith
  have h5 : ((2 : ℝ) ^ q.2)⁻¹ = 2 ^ (-q.2) := (Real.rpow_neg two_pos.le _).symm
  have h6 : (0 : ℝ) < 2 ^ q.2 := by positivity
  ext i
  rw [invert_apply, norm_cableRay_of_le hσ h2.le]
  fin_cases i <;>
  · simp only [cableRay, spread_cableHeight h2.le, spread_cableHeight h4, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [cableHeight_of_le h2.le, cableHeight_of_le h4, ← h5]
    field_simp

/-- A point of the cable with parameter `t > -1` has no other coordinates. -/
theorem injective_cableRay (hσ : σ ^ 2 = 1) {q' : (ℝ × ℝ) × ℝ} (h : -1 < q.2)
    (e : cableRay σ q = cableRay σ q') : q = q' := by
  have h0 := congrArg (fun p : Space => p 0) e
  have h1 := congrArg (fun p : Space => p 1) e
  have h2 := congrArg (fun p : Space => p 2) e
  simp only [cableRay, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have h3 : cableHeight q = cableHeight q' := by
    linear_combination σ / 8 * h2 - (cableHeight q - cableHeight q') * hσ
  have h4 := (spread_pos (cableHeight_pos h)).ne'
  rw [← h3] at h0 h1
  have h5 : q.1 = q'.1 := Prod.ext (mul_right_cancel₀ h4 (by linarith))
    (mul_right_cancel₀ h4 (by linarith))
  refine Prod.ext h5 ((strictMono_cableHeight q.1).injective ?_)
  show cableHeight (q.1, q.2) = cableHeight (q.1, q'.2)
  rw [show (q.1, q'.2) = q' from Prod.ext h5 rfl]
  exact h3

/-- The cable is an immersion at parameters `t > -1`. -/
theorem injective_fderiv_cableRay (hσ : σ ^ 2 = 1) (h : -1 < q.2) :
    Injective (fderiv ℝ (cableRay σ) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ cableHeight q :=
    contDiff_cableHeight.differentiable (by simp) q
  have hs : HasFDerivAt (fun q => spread (cableHeight q))
      (deriv spread (cableHeight q) • fderiv ℝ cableHeight q) q :=
    (contDiff_spread.differentiable (by simp) (cableHeight q)).hasDerivAt.comp_hasFDerivAt q
      hd.hasFDerivAt
  have hc : ∀ (i : Fin 3) (f : (ℝ × ℝ) × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun q => cableRay σ q i) f q → f v = 0 := fun i f hf => by
    have h1 : HasFDerivAt (fun q => cableRay σ q i)
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ (cableRay σ) q)) q :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q
        ((contDiff_cableRay σ).differentiable (by simp) q).hasFDerivAt
    rw [hf.unique h1, ContinuousLinearMap.comp_apply, hv, map_zero]
  have h2 := hc 2 _ ((hd.hasFDerivAt.const_mul σ).const_mul 8)
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have h2' : fderiv ℝ cableHeight q v = 0 := by
    simpa [hσ0] using h2
  have h0 := hc 0 _ ((hasFDerivAt_fst.comp q hasFDerivAt_fst |>.mul hs).const_mul 8)
  have h1 := hc 1 _ ((hasFDerivAt_snd.comp q hasFDerivAt_fst |>.mul hs).const_mul 8)
  have hs0 := (spread_pos (cableHeight_pos h)).ne'
  have h0' : v.1.1 = 0 := by simpa [h2', hs0] using h0
  have h1' : v.1.2 = 0 := by simpa [h2', hs0] using h1
  obtain ⟨d, hd0, hd'⟩ := exists_hasDerivAt_cableHeight q.1 q.2
  have h3 : HasDerivAt (fun t => cableHeight (q.1, t)) (fderiv ℝ cableHeight q (0, 1)) q.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (q.1, t)) q.2 hd.hasFDerivAt
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have h4 : v = v.2 • ((0, 1) : (ℝ × ℝ) × ℝ) :=
    Prod.ext (Prod.ext (by simp [h0']) (by simp [h1'])) (by simp)
  rw [h4, map_smul, ← hd'.unique h3, smul_eq_mul, mul_eq_zero] at h2'
  rw [h4, h2'.resolve_right hd0.ne', zero_smul]

/-! ### The cable -/

/-- The horizontal distance of a point of the cable from the middle of a standard foot. -/
theorem standardFoot_cableRay_apply_zero (i : ℕ) (Z : ℝ) (b : Bool) :
    |standardFoot i Z b (cableRay σ q) 0 - standardFoot i Z b 0 0| =
      |q.1.1 * spread (cableHeight q)| := by
  cases b
  · simp [standardFoot, cableRay]
  · rw [← abs_neg]
    simp [standardFoot, cableRay]

/-- The height of a point of the cable above a standard foot, or below it for `σ = -1`. -/
theorem standardFoot_cableRay_apply_two (hσ : σ ^ 2 = 1) (i : ℕ) (Z : ℝ) (b : Bool) :
    σ * (standardFoot i Z b (cableRay σ q) 2 - Z) = cableHeight q := by
  rw [standardFoot_apply_two]
  simp only [cableRay, Matrix.cons_val]
  linear_combination cableHeight q * hσ

/-- The linear part of a standard foot is injective. -/
theorem injective_footLinear (b : Bool) : Injective (footLinear b) := by
  intro v w h
  refine standardFoot_injective 0 0 b ?_
  rw [standardFoot_eq]
  exact congrArg (· + standardFoot 0 0 b 0) h

/-- **The standard cable is a cable**: the legs on the two feet of the standard handle `i` at the
height `Z` run through the handle, if the columns over its feet are free of other feet. -/
theorem isCable_standardFoot {R : Region} {i : ℕ} {Z h : ℝ} (hσ : σ ^ 2 = 1) (hh : 6 / 5 ≤ h)
    (hφ : standardFoot i Z ∈ R.feet)
    (hfree : ∀ (b : Bool) (p : Space), |p 0 - standardFoot i Z b 0 0| < 1 / 4 → 0 < σ * (p 2 - Z) →
      σ * (p 2 - Z) < h - 3 / 4 → p ∈ R.carrier ∧ ∀ ψ ∈ R.feet, ∀ (c : Bool),
        ∀ v ∈ closedBall (0 : Space) 2, ψ c v = p → ψ = standardFoot i Z ∧ c = b) :
    R.IsCable {x | |x.1| < 1 / 4} 1 h fun b q => standardFoot i Z b (cableRay σ q) := by
  have hmem : ∀ (b : Bool), ∀ q ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1 : ℝ) h,
      standardFoot i Z b (cableRay σ q) ∈ R.carrier ∧ ∀ ψ ∈ R.feet, ∀ (c : Bool),
        ∀ v ∈ closedBall (0 : Space) 2, ψ c v = standardFoot i Z b (cableRay σ q) →
          ψ = standardFoot i Z ∧ c = b := by
    rintro b q ⟨h1, h2, h3⟩
    have h4 := cableHeight_pos h2
    refine hfree b _ ?_ ?_ ?_
    · rw [standardFoot_cableRay_apply_zero, abs_mul, abs_of_pos (spread_pos h4)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (spread_le_one _)).trans_lt h1
    · rwa [standardFoot_cableRay_apply_two hσ]
    · rw [standardFoot_cableRay_apply_two hσ]
      exact (strictMono_cableHeight q.1 h3).trans_eq (cableHeight_of_ge (q := (q.1, h)) hh)
  have hinj : ∀ (b : Bool) (ψ : AttachingMap), ψ = standardFoot i Z → ∀ v w : Space,
      ψ b v = standardFoot i Z b w → v = w := by
    rintro b _ rfl v w h
    exact standardFoot_injective i Z b h
  refine ⟨isOpen_lt (continuous_fst.abs) continuous_const, one_pos, by linarith, fun b =>
    ((contDiff_standardFoot i Z b).comp (contDiff_cableRay σ)).contDiffOn, fun b q hq => ?_,
    fun b q hq => ⟨(hmem b q hq).1, ?_⟩, fun b c q hq q' hq' e => ?_, fun b q hq p => ?_⟩
  · have h1 : Injective (fderiv ℝ (fun q => standardFoot i Z b (cableRay σ q)) q) := by
      have h2 := (((contDiff_standardFoot i Z b).differentiable (by simp)
        (cableRay σ q)).hasFDerivAt.comp q
        ((contDiff_cableRay σ).differentiable (by simp) q).hasFDerivAt).fderiv
      rw [show (fun q => standardFoot i Z b (cableRay σ q)) = standardFoot i Z b ∘ cableRay σ
        from rfl, h2, fderiv_standardFoot]
      exact (injective_footLinear b).comp (injective_fderiv_cableRay hσ hq.2.1)
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun q => standardFoot i Z b (cableRay σ q)) q).toLinearMap)
      (by simp)).1 h1⟩
  · simp only [mem_iUnion, not_exists]
    rintro ψ hψ c ⟨v, hv, e⟩
    obtain ⟨h1, rfl⟩ := (hmem b q hq).2 ψ hψ c v (closedBall_subset_closedBall (by norm_num) hv) e
    rw [hinj c ψ h1 _ _ e] at hv
    exact absurd (mem_closedBall_zero_iff.1 hv) (not_le.2 (half_lt_norm_cableRay hσ hq.2.1))
  · have h1 : ∀ (b : Bool), ∀ q ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1 : ℝ) h,
        |cableRay σ q 0| < 4 := fun b q hq => by
      simp only [cableRay, Matrix.cons_val_zero, abs_mul]
      rw [abs_of_pos (spread_pos (cableHeight_pos hq.2.1)), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 : |q.1.1| < 1 / 4 := hq.1
      have := mul_le_of_le_one_right (abs_nonneg q.1.1) (spread_le_one (cableHeight q))
      linarith
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero (h1 b q hq).le (h1 c q' hq')
      (congrArg (fun p : Space => p 0) e)
    exact ⟨rfl, injective_cableRay hσ hq.2.1 (standardFoot_injective i Z b e)⟩
  · constructor
    · rintro (h | ⟨ψ, hψ, c, v, hv, e, rfl⟩)
      · exact Or.inl h.symm
      · obtain ⟨h1, rfl⟩ := (hmem b q hq).2 ψ hψ c v (mem_closedBall_of_mem_shell hv) e.symm
        obtain rfl := hinj c ψ h1 _ _ e.symm
        have h2 := (cableRay_mem_shell_iff hσ hq.2.1).1 hv
        exact Or.inr ⟨h2, by rw [h1, invert_cableRay hσ hq.2.1 h2]⟩
    · rintro (rfl | ⟨h2, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hφ, b, _, (cableRay_mem_shell_iff hσ hq.2.1).2 h2, rfl, by
          rw [invert_cableRay hσ hq.2.1 h2]⟩

end FurtherNotions.RelativeHandlebody

end
