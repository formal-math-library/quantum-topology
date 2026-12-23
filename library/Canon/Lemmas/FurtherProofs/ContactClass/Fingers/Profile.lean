/-
Profiles of a finger: a fold, a rise and a bump.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profiles of a finger

A finger of a curve near the parameter zero runs as follows: the curve goes on to the point of
parameter `1`, along its leg, back to the leg of the point of parameter `-1`, and along this leg to
the curve again.

## Main definitions

* `FurtherProofs.ContactClass.foldProfile`: the parameter of the leg.
* `FurtherProofs.ContactClass.riseProfile`: the way along the leg.
* `FurtherProofs.ContactClass.bumpProfile`: a bump.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The parameter of the leg on which a finger is. -/
def foldProfile (y : ℝ) : ℝ :=
  -y * (1 - smoothTransition (2 * y - 1) - smoothTransition (-2 * y - 1)) -
    smoothTransition (2 * y - 1) + smoothTransition (-2 * y - 1) +
      (y + 1) * smoothTransition (y - 3) + (y - 1) * smoothTransition (-y - 3)

/-- The way of a finger along the legs. -/
def riseProfile (y : ℝ) : ℝ := (16 - y ^ 2) * (smoothTransition (4 - y) * smoothTransition (4 + y))

/-- A bump about the tip of a finger. -/
def bumpProfile (y : ℝ) : ℝ := smoothTransition (2 - y) * smoothTransition (2 + y)

/-- The slope of the smooth transition is not negative. -/
theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv smoothTransition t :=
  smoothTransition.monotone.deriv_nonneg

/-- The fold is odd. -/
theorem foldProfile_neg (y : ℝ) : foldProfile (-y) = -foldProfile y := by
  simp only [foldProfile, neg_neg, mul_neg, neg_mul]
  ring

/-- The fold is smooth. -/
theorem contDiff_foldProfile : ContDiff ℝ ∞ foldProfile := by
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun y : ℝ => smoothTransition (a * y - b) := fun a b =>
    smoothTransition.contDiff.comp (by fun_prop)
  have h1 := h 2 1
  have h2 := h (-2) 1
  have h3 := h 1 3
  have h4 := h (-1) 3
  simp only [one_mul, neg_mul] at h1 h2 h3 h4
  unfold foldProfile
  simp only [neg_mul]
  fun_prop

/-- The rise is smooth. -/
theorem contDiff_riseProfile : ContDiff ℝ ∞ riseProfile := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ => smoothTransition (4 - y) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun y : ℝ => smoothTransition (4 + y) :=
    smoothTransition.contDiff.comp (by fun_prop)
  unfold riseProfile
  fun_prop

/-- The bump is smooth. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ => smoothTransition (2 - y) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun y : ℝ => smoothTransition (2 + y) :=
    smoothTransition.contDiff.comp (by fun_prop)
  unfold bumpProfile
  fun_prop

/-- The fold at numbers that are not very negative. -/
theorem foldProfile_of_le {y : ℝ} (h : -1 / 2 ≤ y) : foldProfile y =
    -y * (1 - smoothTransition (2 * y - 1)) - smoothTransition (2 * y - 1) +
      (y + 1) * smoothTransition (y - 3) := by
  rw [foldProfile, smoothTransition.zero_of_nonpos (show -2 * y - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show -y - 3 ≤ 0 from sub_nonpos.2
        (neg_le.2 (le_trans (by norm_num) h)))]
  ring

/-- The fold between the tip and the foot of a finger. -/
theorem foldProfile_of_mem {y : ℝ} (h1 : 1 ≤ y) (h3 : y ≤ 3) : foldProfile y = -1 := by
  rw [foldProfile_of_le (le_trans (by norm_num) h1), smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (show y - 3 ≤ 0 from sub_nonpos.2 h3)]
  ring

/-- The fold beyond the tip. -/
theorem foldProfile_of_one_le {y : ℝ} (h : 1 ≤ y) :
    foldProfile y = -1 + (y + 1) * smoothTransition (y - 3) := by
  rw [foldProfile_of_le (le_trans (by norm_num) h), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The fold at the tip. -/
theorem foldProfile_of_abs_lt {y : ℝ} (h : -1 / 2 ≤ y) (h3 : y ≤ 3) : foldProfile y =
    -y * (1 - smoothTransition (2 * y - 1)) - smoothTransition (2 * y - 1) := by
  rw [foldProfile_of_le h, smoothTransition.zero_of_nonpos (show y - 3 ≤ 0 from sub_nonpos.2 h3)]
  ring

/-- Off a finger nothing is folded. -/
theorem foldProfile_eq_self {y : ℝ} (h : 4 ≤ |y|) : foldProfile y = y := by
  have key : ∀ {y : ℝ}, 4 ≤ y → foldProfile y = y := fun {y} h => by
    rw [foldProfile_of_one_le (le_trans (by norm_num) h), smoothTransition.one_of_one_le
        (le_sub_iff_add_le.2 (le_trans (by norm_num) h))]
    ring
  rcases le_abs'.1 h with h | h
  · have := key (y := -y) (le_neg.2 h)
    rw [foldProfile_neg] at this
    linarith
  · exact key h

/-- A fold is negative on the positive side of a finger. -/
theorem foldProfile_lt_zero {y : ℝ} (h0 : 0 < y) (h3 : y ≤ 3) : foldProfile y < 0 := by
  rw [foldProfile_of_abs_lt (le_trans (by norm_num) h0.le) h3]
  have h1 := smoothTransition.nonneg (2 * y - 1)
  have h2 := smoothTransition.le_one (2 * y - 1)
  rcases h2.eq_or_lt with h2 | h2
  · rw [h2]
    norm_num
  · nlinarith

/-- A finger stays in its zone. -/
theorem abs_foldProfile_lt {y : ℝ} (h : |y| < 4) : |foldProfile y| < 4 := by
  have key : ∀ {y : ℝ}, 0 ≤ y → y < 4 → |foldProfile y| < 4 := fun {y} h0 h4 => by
    rcases le_or_gt y 3 with h3 | h3
    · have h1 := smoothTransition.nonneg (2 * y - 1)
      have h2 := smoothTransition.le_one (2 * y - 1)
      rw [foldProfile_of_abs_lt (le_trans (by norm_num) h0) h3, abs_lt]
      constructor <;> nlinarith
    · have h1 := smoothTransition.nonneg (y - 3)
      have h2 := smoothTransition.le_one (y - 3)
      rw [foldProfile_of_one_le (by linarith), abs_lt]
      constructor <;> nlinarith
  rcases le_total 0 y with h0 | h0
  · exact key h0 (abs_lt.1 h).2
  · have := key (y := -y) (neg_nonneg.2 h0) (neg_lt.2 (abs_lt.1 h).1)
    rwa [foldProfile_neg, abs_neg] at this

/-- The derivative of the transition, moved and scaled. -/
theorem hasDerivAt_smoothTransition_mul_sub (a b y : ℝ) :
    HasDerivAt (fun y => smoothTransition (a * y - b)) (a * deriv smoothTransition (a * y - b)) y := by
  have h1 : HasDerivAt smoothTransition (deriv smoothTransition (a * y - b)) (a * y - b) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => a * y - b) a y := by
    simpa using ((hasDerivAt_id y).const_mul a).sub_const b
  exact (h1.comp y h2).congr_deriv (mul_comm _ _)

/-- At the tip a finger goes backwards. -/
theorem deriv_foldProfile_neg {y : ℝ} (h : |y| < 1) : deriv foldProfile y < 0 := by
  have key : ∀ {y : ℝ}, -1 / 2 < y → y < 1 → deriv foldProfile y < 0 := fun {y} h0 h1 => by
    have e : foldProfile =ᶠ[𝓝 y] fun y =>
        -y * (1 - smoothTransition (2 * y - 1)) - smoothTransition (2 * y - 1) := by
      filter_upwards [Ioo_mem_nhds h0 h1] with z hz
      exact foldProfile_of_abs_lt hz.1.le (by linarith [hz.2])
    have h2 := hasDerivAt_smoothTransition_mul_sub 2 1 y
    have h3 := ((hasDerivAt_id y).neg.mul (h2.const_sub 1)).sub h2
    have h4 : deriv foldProfile y = _ := e.deriv_eq.trans h3.deriv
    rw [h4]
    have h5 := deriv_smoothTransition_nonneg (2 * y - 1)
    have h6 := smoothTransition.lt_one_of_lt_one (x := 2 * y - 1) (by linarith)
    simp only [Pi.neg_apply, id]
    nlinarith
  rcases le_total 0 y with h0 | h0
  · exact key (lt_of_lt_of_le (by norm_num) h0) (abs_lt.1 h).2
  · have h1 := key (y := -y) (by linarith) (neg_lt.2 (abs_lt.1 h).1)
    have h2 : deriv foldProfile (-y) = deriv foldProfile y := by
      have h3 := deriv_comp_neg foldProfile y
      rw [show (fun x => foldProfile (-x)) = fun x => -foldProfile x from
        funext foldProfile_neg, deriv.fun_neg] at h3
      linarith
    rwa [h2] at h1

/-- Off the legs a finger goes forwards. -/
theorem deriv_foldProfile_pos {y : ℝ} (h : 3 < |y|) : 0 < deriv foldProfile y := by
  have key : ∀ {y : ℝ}, 3 < y → 0 < deriv foldProfile y := fun {y} h0 => by
    have e : foldProfile =ᶠ[𝓝 y] fun y => -1 + (y + 1) * smoothTransition (1 * y - 3) := by
      filter_upwards [Ioi_mem_nhds h0] with z hz
      rw [one_mul]
      exact foldProfile_of_one_le (le_trans (by norm_num) (mem_Ioi.1 hz).le)
    have h2 := hasDerivAt_smoothTransition_mul_sub 1 3 y
    have h3 := (((hasDerivAt_id y).add_const 1).mul h2).const_add (-1)
    have h4 : deriv foldProfile y = _ := e.deriv_eq.trans h3.deriv
    rw [h4]
    have h5 := deriv_smoothTransition_nonneg (1 * y - 3)
    have h6 := smoothTransition.pos_of_pos (x := 1 * y - 3) (by linarith)
    simp only [id]
    nlinarith
  rcases lt_abs.1 h with h0 | h0
  · exact key h0
  · have h1 := key h0
    have h2 : deriv foldProfile (-y) = deriv foldProfile y := by
      have h3 := deriv_comp_neg foldProfile y
      rw [show (fun x => foldProfile (-x)) = fun x => -foldProfile x from
        funext foldProfile_neg, deriv.fun_neg] at h3
      linarith
    rwa [h2] at h1

/-- Far along the legs the rise is a parabola. -/
theorem riseProfile_of_le {y : ℝ} (h : |y| ≤ 3) : riseProfile y = 16 - y ^ 2 := by
  have := abs_le.1 h
  rw [riseProfile, smoothTransition.one_of_one_le (le_sub_comm.1 (this.2.trans (by norm_num))),
    smoothTransition.one_of_one_le (sub_le_iff_le_add'.1 (le_trans (by norm_num) this.1)), mul_one,
        mul_one]

/-- Off a finger nothing rises. -/
theorem riseProfile_eq_zero {y : ℝ} (h : 4 ≤ |y|) : riseProfile y = 0 := by
  rw [riseProfile]
  rcases le_abs'.1 h with h | h
  · rw [smoothTransition.zero_of_nonpos (show 4 + y ≤ 0 from le_sub_iff_add_le'.1
      (h.trans (by norm_num))), mul_zero, mul_zero]
  · rw [smoothTransition.zero_of_nonpos (show 4 - y ≤ 0 from sub_nonpos.2 h), zero_mul, mul_zero]

/-- The rise is not negative. -/
theorem riseProfile_nonneg (y : ℝ) : 0 ≤ riseProfile y := by
  rcases le_or_gt 4 |y| with h | h
  · rw [riseProfile_eq_zero h]
  · have := abs_lt.1 h
    exact mul_nonneg (by nlinarith) (mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _))

/-- Near the curve the rise is small. -/
theorem riseProfile_lt {y : ℝ} (h : 3 < |y|) : riseProfile y < 7 := by
  rcases le_or_gt 4 |y| with h' | h'
  · rw [riseProfile_eq_zero h']
    norm_num
  · have h1 : 9 < y ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h2 : y ^ 2 < 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    have h3 := mul_le_one₀ (smoothTransition.le_one (4 - y)) (smoothTransition.nonneg (4 + y))
      (smoothTransition.le_one (4 + y))
    have h4 := mul_nonneg (smoothTransition.nonneg (4 - y)) (smoothTransition.nonneg (4 + y))
    rw [riseProfile]
    nlinarith

/-- On the legs the rise is regular. -/
theorem deriv_riseProfile {y : ℝ} (h : |y| ≤ 3) : deriv riseProfile y = -(2 * y) := by
  have h1 := hasDerivAt_smoothTransition_mul_sub (-1) (-4) y
  have h2 := hasDerivAt_smoothTransition_mul_sub 1 (-4) y
  have h3 := ((hasDerivAt_pow 2 y).const_sub 16).mul (h1.mul h2)
  have h0 : ∀ {t : ℝ}, 1 ≤ t → deriv smoothTransition t = 0 := fun {t} ht => by
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [smoothTransition.one_of_one_le ht]
    exact smoothTransition.le_one s
  have hy := abs_le.1 h
  have h4 : riseProfile = fun y => (16 - y ^ 2) *
      (smoothTransition (-1 * y - -4) * smoothTransition (1 * y - -4)) := funext fun y => by
    rw [riseProfile, show -1 * y - -4 = 4 - y by ring, show 1 * y - -4 = 4 + y by ring]
  rw [h4]
  refine h3.deriv.trans ?_
  rw [Pi.mul_apply, h0 (show (1 : ℝ) ≤ -1 * y - -4 by linarith),
    h0 (show (1 : ℝ) ≤ 1 * y - -4 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -1 * y - -4 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 * y - -4 by linarith)]
  norm_num

/-- The bump is one at the tip. -/
theorem bumpProfile_eq_one {y : ℝ} (h : |y| ≤ 1) : bumpProfile y = 1 := by
  have := abs_le.1 h
  rw [bumpProfile, smoothTransition.one_of_one_le (le_sub_comm.1 (this.2.trans (by norm_num))),
    smoothTransition.one_of_one_le (sub_le_iff_le_add'.1 (le_trans (by norm_num) this.1)), mul_one]

/-- The bump is zero far from the tip. -/
theorem bumpProfile_eq_zero {y : ℝ} (h : 2 ≤ |y|) : bumpProfile y = 0 := by
  rw [bumpProfile]
  rcases le_abs'.1 h with h | h
  · rw [smoothTransition.zero_of_nonpos (show 2 + y ≤ 0 by linarith), mul_zero]
  · rw [smoothTransition.zero_of_nonpos (show 2 - y ≤ 0 by linarith), zero_mul]

/-- The bump lies between zero and one. -/
theorem bumpProfile_mem (y : ℝ) : bumpProfile y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- **Fingers are embedded.**  Two points of a finger at the same place of one leg are equal or lie
on the two sides of the finger, before and behind it. -/
theorem eq_of_foldProfile_eq {y z : ℝ} (h : foldProfile y = foldProfile z)
    (h' : riseProfile y = riseProfile z) : y = z ∨ (y < -3 ∧ 3 < z) ∨ (z < -3 ∧ 3 < y) := by
  rcases le_or_gt 4 |y| with hy | hy <;> rcases le_or_gt 4 |z| with hz | hz
  · rw [foldProfile_eq_self hy, foldProfile_eq_self hz] at h
    exact Or.inl h
  · rw [foldProfile_eq_self hy] at h
    exact absurd (h ▸ hy) (abs_foldProfile_lt hz).not_ge
  · rw [foldProfile_eq_self hz] at h
    exact absurd (h ▸ hz) (abs_foldProfile_lt hy).not_ge
  rcases le_or_gt |y| 3 with hy3 | hy3 <;> rcases le_or_gt |z| 3 with hz3 | hz3
  · rw [riseProfile_of_le hy3, riseProfile_of_le hz3] at h'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show y ^ 2 = z ^ 2 by linarith) with h1 | h1
    · exact Or.inl h1
    · rw [h1, foldProfile_neg] at h
      rcases lt_trichotomy z 0 with h0 | h0 | h0
      · have := foldProfile_lt_zero (y := -z) (neg_pos.2 h0) (neg_le.2 (abs_le.1 hz3).1)
        rw [foldProfile_neg] at this
        linarith
      · exact Or.inl (by rw [h1, h0, neg_zero])
      · have := foldProfile_lt_zero h0 (abs_le.1 hz3).2
        linarith
  · have h1 := riseProfile_lt hz3
    have h2 : y ^ 2 ≤ 9 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    rw [← h', riseProfile_of_le hy3] at h1
    linarith
  · have h1 := riseProfile_lt hy3
    have h2 : z ^ 2 ≤ 9 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z]
    rw [h', riseProfile_of_le hz3] at h1
    linarith
  · have hm : StrictMonoOn foldProfile (Ici 3) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 3) contDiff_foldProfile.continuous.continuousOn
        fun x hx => deriv_foldProfile_pos ?_
      rw [interior_Ici] at hx
      exact hx.trans_le (le_abs_self x)
    rcases lt_abs.1 hy3 with h1 | h1 <;> rcases lt_abs.1 hz3 with h2 | h2
    · exact Or.inl (hm.injOn h1.le h2.le h)
    · exact Or.inr (Or.inr ⟨lt_neg.2 h2, h1⟩)
    · exact Or.inr (Or.inl ⟨lt_neg.2 h1, h2⟩)
    · have h3 := hm.injOn h1.le h2.le (by rw [foldProfile_neg, foldProfile_neg, h])
      exact Or.inl (neg_injective h3)

end FurtherProofs.ContactClass
