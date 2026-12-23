/-
The forms of a slide of one point along the real axis: their integrals, and the comparison of
the holonomy of the slide with that of a model in which the fixed points have been moved.
-/
import Canon.Lemmas.Kontsevich.Plat.SlabAsymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Perturbation of the forms of a slide

A point `z t` moves monotonically along the real axis, past fixed real points.  The chord that
joins the moving point to a fixed point `y` contributes the form `z' / (z - y)` to the
connection.  This file computes the integrals of the absolute values of these forms and of
their differences, and draws the consequences for the holonomy of a slab.

## Main results

* `Kontsevich.Plat.integral_deriv_div_sub`, `Kontsevich.Plat.integral_abs_deriv_div_sub`: the
  integral of `z' / (z - y)` and of its absolute value is a difference of logarithms.
* `Kontsevich.Plat.integral_abs_deriv_div_sub_le`: it is at most the length of the path divided
  by the distance of `y` from the ends of the path.
* `Kontsevich.Plat.integral_abs_deriv_div_sub_sub_le`: the forms of two fixed points `y`, `y'`
  on the same side of the path differ, in the mean, by at most `2 |y - y'| / d`, where `d`
  bounds from below the distances of the two points from the ends of the path.
* `Kontsevich.Plat.IsSlide.asympEq_slabHol`: along a family of slides, the holonomy of the
  forms of the chords from the moving point is asymptotically equal to the holonomy of a model
  in which far points are dropped and points of a cluster are moved to one point of it.
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

/-! ### Logarithms -/

/-- The logarithms of two positive numbers differ by at most their distance divided by the
smaller of the two. -/
theorem abs_log_sub_log_le_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |Real.log p - Real.log q| ≤ |p - q| / min p q := by
  have key : ∀ {u v : ℝ}, 0 < u → 0 < v → v ≤ u → Real.log u - Real.log v ≤ (u - v) / v := by
    intro u v hu hv _
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h1
    have e : u / v - 1 = (u - v) / v := by field_simp
    rw [← e]
    exact h1
  rcases le_total q p with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hq h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key hp hq h
  · rw [min_eq_left h, abs_sub_comm, abs_sub_comm p q,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hp h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key hq hp h

/-- The logarithms of two numbers of the same sign differ by at most their distance divided by
the smaller of their absolute values. -/
theorem abs_log_sub_log_le {u v : ℝ} (h : 0 < u * v) :
    |Real.log u - Real.log v| ≤ |u - v| / min |u| |v| := by
  have hu : u ≠ 0 := fun h0 => by simp [h0] at h
  have hv : v ≠ 0 := fun h0 => by simp [h0] at h
  have h1 := abs_log_sub_log_le_of_pos (abs_pos.2 hu) (abs_pos.2 hv)
  rw [Real.log_abs, Real.log_abs] at h1
  refine h1.trans (div_le_div_of_nonneg_right (abs_abs_sub_abs_le u v) ?_)
  exact le_min (abs_nonneg _) (abs_nonneg _)

/-! ### The form of the chord from a moving point to a fixed point -/

section Scalar

variable {z z' : ℝ → ℝ} {a b y y' : ℝ}

/-- A path that is differentiable at the points of an interval is continuous on it. -/
theorem continuousOn_of_forall_hasDerivAt (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) :
    ContinuousOn z (Icc b a) := fun t ht => (hz t ht).continuousAt.continuousWithinAt

/-- The form `z' / (z - y)` of a fixed point off the path is continuous. -/
theorem continuousOn_deriv_div_sub (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t)
    (hz' : ContinuousOn z' (Icc b a)) (hy : ∀ t ∈ Icc b a, z t ≠ y) :
    ContinuousOn (fun t => z' t / (z t - y)) (Icc b a) :=
  hz'.div ((continuousOn_of_forall_hasDerivAt hz).sub continuousOn_const) fun t ht =>
    sub_ne_zero.2 (hy t ht)

/-- The form `z' / (z - y)` of a fixed point off the path is integrable. -/
theorem intervalIntegrable_deriv_div_sub (hab : b ≤ a)
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc b a))
    (hy : ∀ t ∈ Icc b a, z t ≠ y) :
    IntervalIntegrable (fun t => z' t / (z t - y)) volume b a :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hab]
    exact continuousOn_deriv_div_sub hz hz' hy)

/-- **The integral of the form of a fixed point** along a path that avoids it is the increase
of the logarithm of the distance to the point. -/
theorem integral_deriv_div_sub (hab : b ≤ a) (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t)
    (hz' : ContinuousOn z' (Icc b a)) (hy : ∀ t ∈ Icc b a, z t ≠ y) :
    ∫ t in b..a, z' t / (z t - y) = Real.log (z a - y) - Real.log (z b - y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (z t - y))
    (fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact HasDerivAt.log ((hz t ht).sub_const y) (sub_ne_zero.2 (hy t ht)))
    (intervalIntegrable_deriv_div_sub hab hz hz' hy)

/-- The integral of the absolute value of an integrable function that does not change sign is
the absolute value of its integral. -/
theorem integral_abs_eq_abs_integral {f : ℝ → ℝ} (hab : b ≤ a)
    (h : (∀ t ∈ Icc b a, 0 ≤ f t) ∨ ∀ t ∈ Icc b a, f t ≤ 0) :
    ∫ t in b..a, |f t| = |∫ t in b..a, f t| := by
  rcases h with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab h)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact abs_of_nonneg (h t ht)
  · have h0 : ∫ t in b..a, f t ≤ 0 := by
      have h1 := intervalIntegral.integral_nonneg (f := fun t => -f t) (μ := volume) hab
        fun t ht => neg_nonneg.2 (h t ht)
      rw [intervalIntegral.integral_neg] at h1
      linarith
    rw [abs_of_nonpos h0, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact abs_of_nonpos (h t ht)

/-- The form of a fixed point on one side of a monotone path does not change sign. -/
theorem deriv_div_sub_sign (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) :
    (∀ t ∈ Icc b a, 0 ≤ z' t / (z t - y)) ∨ ∀ t ∈ Icc b a, z' t / (z t - y) ≤ 0 := by
  rcases hmono with hm | hm <;> rcases hside with hs | hs
  · exact Or.inl fun t ht => div_nonneg (hm t ht) (sub_nonneg.2 (hs t ht).le)
  · exact Or.inr fun t ht => div_nonpos_of_nonneg_of_nonpos (hm t ht) (sub_nonpos.2 (hs t ht).le)
  · exact Or.inr fun t ht => div_nonpos_of_nonpos_of_nonneg (hm t ht) (sub_nonneg.2 (hs t ht).le)
  · exact Or.inl fun t ht => div_nonneg_of_nonpos (hm t ht) (sub_nonpos.2 (hs t ht).le)

/-- A point on one side of a path is off the path. -/
theorem ne_of_side (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) :
    ∀ t ∈ Icc b a, z t ≠ y := fun t ht => by
  rcases hside with hs | hs
  · exact (hs t ht).ne'
  · exact (hs t ht).ne

/-- **The mean of the form of a fixed point** on one side of a monotone path is the absolute
value of the increase of the logarithm of the distance to the point. -/
theorem integral_abs_deriv_div_sub (hab : b ≤ a) (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t)
    (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) :
    ∫ t in b..a, |z' t / (z t - y)| = |Real.log (z a - y) - Real.log (z b - y)| := by
  rw [integral_abs_eq_abs_integral hab (deriv_div_sub_sign hmono hside),
    integral_deriv_div_sub hab hz hz' (ne_of_side hside)]

/-- **The mean of the form of a far point.**  The integral of the absolute value of the form of
a fixed point on one side of a monotone path is at most the distance of the two ends of the
path divided by a lower bound `d` for the distances of the point from the two ends. -/
theorem integral_abs_deriv_div_sub_le (hab : b ≤ a)
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) {d : ℝ} (hd : 0 < d)
    (hda : d ≤ |z a - y|) (hdb : d ≤ |z b - y|) :
    ∫ t in b..a, |z' t / (z t - y)| ≤ |z a - z b| / d := by
  rw [integral_abs_deriv_div_sub hab hz hz' hmono hside]
  have hpos : 0 < (z a - y) * (z b - y) := by
    rcases hside with hs | hs
    · exact mul_pos (sub_pos.2 (hs a (right_mem_Icc.2 hab))) (sub_pos.2 (hs b (left_mem_Icc.2 hab)))
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hs a (right_mem_Icc.2 hab)))
        (sub_neg.2 (hs b (left_mem_Icc.2 hab)))
  refine (abs_log_sub_log_le hpos).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd (le_min hda hdb)

/-- **The mean of the difference of the forms of two fixed points** on the same side of a
monotone path is at most `2 |y - y'| / d`, where `d` is a lower bound for the distances of the
two points from the two ends of the path. -/
theorem integral_abs_deriv_div_sub_sub_le (hab : b ≤ a)
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t ∧ y' < z t) ∨ ∀ t ∈ Icc b a, z t < y ∧ z t < y')
    {d : ℝ} (hd : 0 < d) (hda : d ≤ |z a - y|) (hda' : d ≤ |z a - y'|) (hdb : d ≤ |z b - y|)
    (hdb' : d ≤ |z b - y'|) :
    ∫ t in b..a, |z' t / (z t - y) - z' t / (z t - y')| ≤ 2 * |y - y'| / d := by
  have hy : ∀ t ∈ Icc b a, z t ≠ y := fun t ht => by
    rcases hside with hs | hs
    · exact (hs t ht).1.ne'
    · exact (hs t ht).1.ne
  have hy' : ∀ t ∈ Icc b a, z t ≠ y' := fun t ht => by
    rcases hside with hs | hs
    · exact (hs t ht).2.ne'
    · exact (hs t ht).2.ne
  -- the product of the two distances is positive
  have hprod : ∀ t ∈ Icc b a, 0 < (z t - y) * (z t - y') := fun t ht => by
    rcases hside with hs | hs
    · exact mul_pos (sub_pos.2 (hs t ht).1) (sub_pos.2 (hs t ht).2)
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hs t ht).1) (sub_neg.2 (hs t ht).2)
  -- the difference of the two forms
  have hdiff : ∀ t ∈ Icc b a, z' t / (z t - y) - z' t / (z t - y') =
      z' t * (y - y') / ((z t - y) * (z t - y')) := fun t ht => by
    have h1 : z t - y ≠ 0 := sub_ne_zero.2 (hy t ht)
    have h2 : z t - y' ≠ 0 := sub_ne_zero.2 (hy' t ht)
    field_simp
    ring
  -- it does not change sign
  have hsign : (∀ t ∈ Icc b a, 0 ≤ z' t / (z t - y) - z' t / (z t - y')) ∨
      ∀ t ∈ Icc b a, z' t / (z t - y) - z' t / (z t - y') ≤ 0 := by
    rcases hmono with hm | hm <;> rcases le_total y' y with hyy | hyy
    · refine Or.inl fun t ht => ?_
      rw [hdiff t ht]
      exact div_nonneg (mul_nonneg (hm t ht) (sub_nonneg.2 hyy)) (hprod t ht).le
    · refine Or.inr fun t ht => ?_
      rw [hdiff t ht]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hm t ht) (sub_nonpos.2 hyy)) (hprod t ht).le
    · refine Or.inr fun t ht => ?_
      rw [hdiff t ht]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hm t ht) (sub_nonneg.2 hyy)) (hprod t ht).le
    · refine Or.inl fun t ht => ?_
      rw [hdiff t ht]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hm t ht) (sub_nonpos.2 hyy))
        (hprod t ht).le
  rw [integral_abs_eq_abs_integral hab hsign,
    intervalIntegral.integral_sub (intervalIntegrable_deriv_div_sub hab hz hz' hy)
      (intervalIntegrable_deriv_div_sub hab hz hz' hy'),
    integral_deriv_div_sub hab hz hz' hy, integral_deriv_div_sub hab hz hz' hy']
  have ha := abs_log_sub_log_le (hprod a (right_mem_Icc.2 hab))
  have hb := abs_log_sub_log_le (hprod b (left_mem_Icc.2 hab))
  rw [sub_sub_sub_cancel_left] at ha hb
  have ha' : |Real.log (z a - y) - Real.log (z a - y')| ≤ |y' - y| / d :=
    ha.trans (div_le_div_of_nonneg_left (abs_nonneg _) hd (le_min hda hda'))
  have hb' : |Real.log (z b - y) - Real.log (z b - y')| ≤ |y' - y| / d :=
    hb.trans (div_le_div_of_nonneg_left (abs_nonneg _) hd (le_min hdb hdb'))
  have e : Real.log (z a - y) - Real.log (z b - y) -
      (Real.log (z a - y') - Real.log (z b - y')) =
      (Real.log (z a - y) - Real.log (z a - y')) -
        (Real.log (z b - y) - Real.log (z b - y')) := by ring
  rw [e, abs_sub_comm y y', mul_div_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add ha' hb')

end Scalar

/-! ### The forms as complex functions -/

section Complex

variable {z z' : ℝ → ℝ} {a b y y' : ℝ}

/-- The form of the chord from a point `z` that moves on the real axis to a fixed real point
`y`, as a complex function of the time: `z' / (z - y)`. -/
def slideForm (z z' : ℝ → ℝ) (y : ℝ) (t : ℝ) : ℂ :=
  ((z' t / (z t - y) : ℝ) : ℂ)

/-- The form of a chord is the quotient of the complex numbers `z'` and `z - y`. -/
theorem slideForm_eq (z z' : ℝ → ℝ) (y t : ℝ) :
    slideForm z z' y t = (z' t : ℂ) / ((z t : ℂ) - (y : ℂ)) := by
  rw [slideForm, Complex.ofReal_div, Complex.ofReal_sub]

/-- The absolute value of the form of a chord. -/
theorem norm_slideForm (z z' : ℝ → ℝ) (y t : ℝ) :
    ‖slideForm z z' y t‖ = |z' t / (z t - y)| := by
  rw [slideForm, Complex.norm_real, Real.norm_eq_abs]

/-- The absolute value of the difference of the forms of two chords. -/
theorem norm_slideForm_sub (z z' : ℝ → ℝ) (y y' t : ℝ) :
    ‖slideForm z z' y t - slideForm z z' y' t‖ = |z' t / (z t - y) - z' t / (z t - y')| := by
  rw [slideForm, slideForm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The form of a chord to a fixed point off the path is integrable. -/
theorem intervalIntegrable_slideForm (hab : b ≤ a)
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc b a))
    (hy : ∀ t ∈ Icc b a, z t ≠ y) : IntervalIntegrable (slideForm z z' y) volume b a :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_deriv_div_sub hz hz' hy))

/-- **The mean of the form of a chord** to a fixed point on one side of a monotone path is the
absolute value of the increase of the logarithm of the distance to the point. -/
theorem integral_norm_slideForm (hab : b ≤ a) (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t)
    (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) :
    ∫ t in b..a, ‖slideForm z z' y t‖ = |Real.log (z a - y) - Real.log (z b - y)| := by
  simp only [norm_slideForm]
  exact integral_abs_deriv_div_sub hab hz hz' hmono hside

/-- **The mean of the form of a chord to a far point** is at most the distance of the two ends
of the path divided by a lower bound for the distances of the point from the two ends. -/
theorem integral_norm_slideForm_le (hab : b ≤ a) (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t)
    (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t) ∨ ∀ t ∈ Icc b a, z t < y) {d : ℝ} (hd : 0 < d)
    (hda : d ≤ |z a - y|) (hdb : d ≤ |z b - y|) :
    ∫ t in b..a, ‖slideForm z z' y t‖ ≤ |z a - z b| / d := by
  simp only [norm_slideForm]
  exact integral_abs_deriv_div_sub_le hab hz hz' hmono hside hd hda hdb

/-- **The mean of the difference of the forms of the chords to two fixed points** on the same
side of a monotone path is at most `2 |y - y'| / d`, where `d` is a lower bound for the
distances of the two points from the two ends of the path. -/
theorem integral_norm_slideForm_sub_le (hab : b ≤ a)
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc b a))
    (hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0)
    (hside : (∀ t ∈ Icc b a, y < z t ∧ y' < z t) ∨ ∀ t ∈ Icc b a, z t < y ∧ z t < y')
    {d : ℝ} (hd : 0 < d) (hda : d ≤ |z a - y|) (hda' : d ≤ |z a - y'|) (hdb : d ≤ |z b - y|)
    (hdb' : d ≤ |z b - y'|) :
    ∫ t in b..a, ‖slideForm z z' y t - slideForm z z' y' t‖ ≤ 2 * |y - y'| / d := by
  simp only [norm_slideForm_sub]
  exact integral_abs_deriv_div_sub_sub_le hab hz hz' hmono hside hd hda hda' hdb hdb'

/-- In the coordinate `ζ = (z - x₀) / (x₁ - x₀)`, which puts the fixed points `x₀` and `x₁` at
`0` and `1`, the form `ζ' / ζ` is the form of the chord to `x₀`. -/
theorem div_eq_slideForm_zero {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (z z' : ℝ → ℝ) (t : ℝ) :
    ((z' t : ℂ) / ((x₁ : ℂ) - x₀)) / (((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀)) =
      slideForm z z' x₀ t := by
  have h' : ((x₁ : ℂ) - x₀) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
  rw [slideForm_eq, div_div_div_cancel_right₀ h']

/-- In the coordinate `ζ = (z - x₀) / (x₁ - x₀)`, which puts the fixed points `x₀` and `x₁` at
`0` and `1`, the form `ζ' / (ζ - 1)` is the form of the chord to `x₁`. -/
theorem div_sub_one_eq_slideForm_one {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (z z' : ℝ → ℝ) (t : ℝ) :
    ((z' t : ℂ) / ((x₁ : ℂ) - x₀)) / (((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀) - 1) =
      slideForm z z' x₁ t := by
  have h' : ((x₁ : ℂ) - x₀) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
  have e : ((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀) - 1 = ((z t : ℂ) - x₁) / ((x₁ : ℂ) - x₀) := by
    field_simp
    ring
  rw [slideForm_eq, e, div_div_div_cancel_right₀ h']

end Complex

/-! ### Perturbation of the holonomy, letter by letter -/

section Holonomy

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- The absolute value of a real function whose complex form is negligible is negligible. -/
theorem abs_mem_negligible {f : ℝ → ℝ} (hf : (fun ε => (f ε : ℂ)) ∈ negligible) :
    (fun ε => ((|f ε| : ℝ) : ℂ)) ∈ negligible :=
  mem_negligible_of_norm_le hf (Filter.Eventually.of_forall fun ε => by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])

end Holonomy

end Plat

end Kontsevich

end
