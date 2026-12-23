/-
An annulus between a plat and an outline.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Plat
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineSides

/-!
# An annulus between a plat and an outline

The sheet between the caps goes on below the plane by the vertical planes through the feet, where
the lower arcs of the plat lie. In it the plat and the outline with the top edge over the feet
`x = 1` bound an annulus. It consists of segments between points of the plat and of the outline
with the same parameter on the circle.

## Main definitions

* `Canon.PlatModel.sheetPoint`: the points of the annulus, before the plane diffeomorphism.

## Main results

* `Canon.PlatModel.sheetPoint_injective`: the annulus is embedded.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Knot.SliceRibbon.Lisca.Chessboard (cupFall cupFall_of_abs_le cupFall_nonneg)

variable {c d s t v : ℝ}

/-! ### Rounded signs -/

theorem monotone_roundedSign : Monotone roundedSign := fun x y h => by
  have := smoothTransition.monotone (show (5 / 4 * x + 1) / 2 ≤ (5 / 4 * y + 1) / 2 by linarith)
  rw [roundedSign, roundedSign]
  linarith

theorem roundedSign_zero : roundedSign 0 = 0 := by
  have := roundedSign_neg 0
  rw [neg_zero] at this
  linarith

theorem roundedSign_pos (h : 0 < s) : 0 < roundedSign s := by
  rcases le_total s (4 / 5) with h1 | h1
  · rw [← roundedSign_zero]
    exact strictMonoOn_roundedSign ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h
  · rw [roundedSign_of_le h1]
    exact one_pos

theorem outerSign_sq_of_le (h : 4 / 5 ≤ |c|) : outerSign c ^ 2 = 1 := by
  have key : ∀ {x : ℝ}, 4 / 5 ≤ x → outerSign x = 1 := fun {x} h => by
    rw [outerSign, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  rcases le_abs.1 h with h | h
  · rw [key h, one_pow]
  · rw [← neg_sq, ← outerSign_neg, key h, one_pow]

theorem outerSign_sq_le_one (x : ℝ) : outerSign x ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le, outerSign]
  constructor <;> linarith [smoothTransition.nonneg (5 * x - 3),
    smoothTransition.le_one (5 * x - 3), smoothTransition.nonneg (-(5 * x) - 3),
    smoothTransition.le_one (-(5 * x) - 3)]

theorem monotone_outerSign : Monotone outerSign := fun x y h => by
  have h1 := smoothTransition.monotone (show 5 * x - 3 ≤ 5 * y - 3 by linarith)
  have h2 := smoothTransition.monotone (show -(5 * y) - 3 ≤ -(5 * x) - 3 by linarith)
  rw [outerSign, outerSign]
  linarith

/-! ### The lower arcs of the plat -/

/-- The straightened circles narrow with the height. -/
theorem cupFall_mono {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : b ^ 2 ≤ 1) : cupFall a ≤ cupFall b := by
  have ha := one_sub_heightCutoff_pos a
  have hb' := one_sub_heightCutoff_pos b
  refine sub_le_sub_left ?_ 1
  rw [verticalStretch, verticalStretch, inv_pow, inv_pow, sq_sqrt ha.le, sq_sqrt hb'.le,
    inv_mul_le_iff₀ hb', ← mul_assoc, mul_comm _ (1 - heightCutoff (a ^ 2))⁻¹, mul_assoc,
    le_inv_mul_iff₀ ha]
  have h1 := smoothTransition.monotone (show (1 / 4 - b ^ 2) / (1 / 4 - 1 / 16) ≤
    (1 / 4 - a ^ 2) / (1 / 4 - 1 / 16) by gcongr)
  have h2 := smoothTransition.le_one ((1 / 4 - a ^ 2) / (1 / 4 - 1 / 16))
  simp only [heightCutoff]
  generalize smoothTransition ((1 / 4 - a ^ 2) / (1 / 4 - 1 / 16)) = x at *
  generalize smoothTransition ((1 / 4 - b ^ 2) / (1 / 4 - 1 / 16)) = y at *
  have h3 : a ^ 2 * (1 - x) ≤ b ^ 2 * (1 - y) :=
    mul_le_mul h (by linarith) (by linarith) (sq_nonneg b)
  nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - b ^ 2 by linarith),
    mul_nonneg (mul_nonneg (sq_nonneg b) (show 0 ≤ 1 - y by linarith))
      (show 0 ≤ b ^ 2 - a ^ 2 by linarith)]

theorem cupFall_neg (z : ℝ) : cupFall (-z) = cupFall z := by
  rw [cupFall, cupFall, verticalStretch, verticalStretch, neg_sq]

/-- The angle along the lower arcs of the plat, from their lowest points. -/
def armAngle (s : ℝ) : ℝ := 34 / 25 * roundedSign s

/-- The coordinate along the lower arcs of the plat. -/
def armWidth (s : ℝ) : ℝ := verticalStretch (cos (armAngle s)) * sin (armAngle s)

theorem contDiff_armAngle : ContDiff ℝ ∞ armAngle := contDiff_const.mul contDiff_roundedSign

theorem contDiff_armWidth : ContDiff ℝ ∞ armWidth :=
  (contDiff_verticalStretch.comp (contDiff_cos.comp contDiff_armAngle)).mul
    (contDiff_sin.comp contDiff_armAngle)

theorem armAngle_neg (s : ℝ) : armAngle (-s) = -armAngle s := by
  rw [armAngle, armAngle, roundedSign_neg, mul_neg]

theorem armWidth_neg (s : ℝ) : armWidth (-s) = -armWidth s := by
  rw [armWidth, armWidth, armAngle_neg, cos_neg, sin_neg, mul_neg]

theorem cos_armAngle_abs (s : ℝ) : cos (armAngle |s|) = cos (armAngle s) := by
  rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  rw [armAngle_neg, cos_neg]

theorem armAngle_mem (h : 0 ≤ s) : armAngle s ∈ Icc 0 (34 / 25) := by
  have h1 := monotone_roundedSign h
  have h2 := abs_le.1 (abs_roundedSign_le s)
  rw [roundedSign_zero] at h1
  rw [armAngle]
  constructor <;> linarith [h2.2]

theorem lt_cos_armAngle (s : ℝ) : 1 / 5 < cos (armAngle s) := by
  rw [← cos_armAngle_abs]
  have h1 : sin (21 / 100) ≤ cos (armAngle |s|) := by
    rw [← sin_pi_div_two_sub]
    have := armAngle_mem (abs_nonneg s)
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [this.1])
      (by linarith [this.2, pi_gt_d2])
  have h2 := sin_gt_sub_cube (x := 21 / 100) (by norm_num)
  norm_num at h2
  linarith

theorem cos_armAngle_le (h : 3 / 5 < |s|) : cos (armAngle s) ≤ 1 / 4 := by
  rw [← cos_armAngle_abs]
  have h1 := sin_le (x := π / 2 - armAngle |s|)
    (by linarith [(armAngle_mem (abs_nonneg s)).2, pi_gt_three])
  rw [sin_pi_div_two_sub] at h1
  have h2 := lt_roundedSign h
  rw [armAngle] at *
  linarith [pi_lt_d2]

theorem armWidth_sq_add (s : ℝ) : armWidth s ^ 2 + cupFall (cos (armAngle s)) = 1 := by
  rw [armWidth, mul_pow, sin_sq, cupFall]
  ring

theorem armWidth_nonneg (h : 0 ≤ s) : 0 ≤ armWidth s := by
  have := armAngle_mem h
  exact mul_nonneg (verticalStretch_pos _).le (sin_nonneg_of_nonneg_of_le_pi this.1
    (by linarith [this.2, pi_gt_three]))

theorem monotone_armWidth : Monotone armWidth := by
  refine monotone_of_odd_of_monotoneOn_nonneg armWidth_neg fun s hs t ht h => ?_
  refine (sq_le_sq₀ (armWidth_nonneg hs) (armWidth_nonneg ht)).1 ?_
  have h1 : armAngle s ≤ armAngle t :=
    mul_le_mul_of_nonneg_left (monotone_roundedSign h) (by norm_num)
  have h2 := cos_le_cos_of_nonneg_of_le_pi (armAngle_mem hs).1
    (by linarith [(armAngle_mem ht).2, pi_gt_three]) h1
  have h3 := lt_cos_armAngle t
  linarith [armWidth_sq_add s, armWidth_sq_add t,
    cupFall_mono (pow_le_pow_left₀ (by linarith) h2 2) (cos_sq_le_one _)]

theorem armWidth_sq_of_le (h : cos (armAngle s) ≤ 1 / 4) : armWidth s ^ 2 = 1 := by
  have h1 := armWidth_sq_add s
  rwa [cupFall_of_abs_le (abs_le.2 ⟨by linarith [lt_cos_armAngle s], h⟩), add_zero] at h1

/-- The lower arcs are wider than the outline. -/
theorem lt_armWidth (h : 0 < s) : 199 / 200 * roundedSign s < armWidth s := by
  have h1 := armAngle_mem h.le
  have h2 := armWidth_nonneg h.le
  rcases le_total (π / 2 - 1 / 4) (armAngle s) with h3 | h3
  · have h4 := sin_le (x := π / 2 - armAngle s) (by linarith [h1.2, pi_gt_three])
    rw [sin_pi_div_two_sub] at h4
    have h5 := (pow_eq_one_iff_of_nonneg h2 two_ne_zero).1 (armWidth_sq_of_le (by linarith))
    linarith [(abs_le.1 (abs_roundedSign_le s)).2]
  · have h4 : 0 < armAngle s := mul_pos (by norm_num) (roundedSign_pos h)
    have h5 := pi_gt_three
    have h6 : 0 < π / 2 - 1 / 4 := by linarith
    have h7 := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.2 pi_pos.le)
      (show π / 2 - 1 / 4 ∈ Icc 0 π from ⟨h6.le, by linarith⟩)
      (show 0 ≤ 1 - armAngle s / (π / 2 - 1 / 4) by rwa [sub_nonneg, div_le_one h6])
      (show 0 ≤ armAngle s / (π / 2 - 1 / 4) by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, sin_zero, zero_add, div_mul_cancel₀ _ h6.ne',
      sin_pi_div_two_sub] at h7
    have h8 := one_sub_sq_div_two_le_cos (x := 1 / 4)
    have h9 : 1 ≤ verticalStretch (cos (armAngle s)) := by
      refine (one_le_inv₀ (sqrt_pos.2 (one_sub_heightCutoff_pos _))).2 (sqrt_le_one.2 ?_)
      have : 0 ≤ heightCutoff (cos (armAngle s) ^ 2) :=
        mul_nonneg (sq_nonneg _) (smoothTransition.nonneg _)
      linarith
    refine (h7.trans_lt' ?_).trans_le (le_mul_of_one_le_left
      (sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [h1.2])) h9)
    have h10 : roundedSign s = 25 / 34 * armAngle s := by rw [armAngle]; ring
    rw [h10, div_mul_eq_mul_div (armAngle s), lt_div_iff₀ h6]
    nlinarith [show 199 / 200 * (25 / 34) * (π / 2 - 1 / 4) < cos (1 / 4) by linarith [pi_lt_d4]]

/-! ### The sheet -/

/-- The angle along the half cylinder on the outline with the top edge over the feet `x = 1`. -/
def sheetAngle (c : ℝ) : ℝ :=
  (1 / 32 + (π + 1 / 5)) / 2 + ((π + 1 / 5) - 1 / 32) / 2 * roundedSign c

/-- The coordinate `x` on the straightened half cylinder. -/
def sheetX (c : ℝ) : ℝ := verticalStretch (sin (sheetAngle c)) * cos (sheetAngle c)

theorem contDiff_sheetAngle : ContDiff ℝ ∞ sheetAngle :=
  contDiff_const.add (contDiff_const.mul contDiff_roundedSign)

theorem contDiff_sheetX : ContDiff ℝ ∞ sheetX :=
  (contDiff_verticalStretch.comp (contDiff_sin.comp contDiff_sheetAngle)).mul
    (contDiff_cos.comp contDiff_sheetAngle)

theorem monotone_sheetAngle : Monotone sheetAngle := fun a b h => by
  have := monotone_roundedSign h
  rw [sheetAngle, sheetAngle]
  nlinarith [pi_gt_three]

theorem sheetAngle_lt (h : c < d) (hc : c < 4 / 5) (hd : -(4 / 5) < d) :
    sheetAngle c < sheetAngle d := by
  have h1 : max c (-(4 / 5)) < min d (4 / 5) := max_lt (lt_min h hc) (lt_min hd (by norm_num))
  have h2 := (monotone_roundedSign (le_max_left c (-(4 / 5)))).trans_lt ((strictMonoOn_roundedSign
    ⟨le_max_right _ _, h1.le.trans (min_le_right _ _)⟩
    ⟨(le_max_right _ _).trans h1.le, min_le_right _ _⟩ h1).trans_le
      (monotone_roundedSign (min_le_left d (4 / 5))))
  rw [sheetAngle, sheetAngle]
  nlinarith [pi_gt_three]

theorem sheetAngle_mem (c : ℝ) : sheetAngle c ∈ Icc (1 / 32) (π + 1 / 5) := by
  have := abs_le.1 (abs_roundedSign_le c)
  rw [sheetAngle]
  constructor <;> nlinarith [pi_gt_three, this.1, this.2]

theorem sheetAngle_of_lt (h : 3 / 5 < c) : sheetAngle c ∈ Icc (π + 19 / 100) (π + 1 / 5) := by
  refine ⟨?_, (sheetAngle_mem c).2⟩
  have := lt_roundedSign h
  rw [sheetAngle]
  nlinarith [pi_gt_three, pi_lt_d2]

theorem sheetAngle_of_lt_neg (h : c < -(3 / 5)) : sheetAngle c ∈ Icc (1 / 32) (1 / 25) := by
  refine ⟨(sheetAngle_mem c).1, ?_⟩
  have := lt_roundedSign (x := -c) (by linarith)
  rw [roundedSign_neg] at this
  rw [sheetAngle]
  nlinarith [pi_gt_three, pi_lt_d2]

theorem sin_sheetAngle_of_lt (h : 3 / 5 < c) : sin (sheetAngle c) ∈ Ico (-(1 / 5)) 0 := by
  obtain ⟨h1, h2⟩ := sheetAngle_of_lt h
  have h3 := sin_le (x := sheetAngle c - π) (by linarith)
  have h4 := sin_pos_of_pos_of_lt_pi (x := sheetAngle c - π) (by linarith)
    (by linarith [pi_gt_three])
  rw [sin_sub_pi] at h3 h4
  constructor <;> linarith

theorem sin_sheetAngle_of_lt_neg (h : c < -(3 / 5)) : sin (sheetAngle c) ∈ Ioc 0 (1 / 25) := by
  obtain ⟨h1, h2⟩ := sheetAngle_of_lt_neg h
  exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three]),
    (sin_le (by linarith)).trans h2⟩

theorem sin_sheetAngle_ge (c : ℝ) : -(1 / 5) ≤ sin (sheetAngle c) := by
  obtain ⟨h1, h2⟩ := sheetAngle_mem c
  exact neg_le_sin ⟨by linarith, h2⟩

theorem cos_sheetAngle_of_lt (h : 3 / 5 < c) : cos (sheetAngle c) < 0 := by
  obtain ⟨h1, h2⟩ := sheetAngle_of_lt h
  exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_gt_three]) (by linarith [pi_gt_three])

theorem cos_sheetAngle_of_lt_neg (h : c < -(3 / 5)) : 0 < cos (sheetAngle c) := by
  obtain ⟨h1, h2⟩ := sheetAngle_of_lt_neg h
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

theorem sheetX_sq (h : sin (sheetAngle c) ≤ 1 / 4) : sheetX c ^ 2 = 1 := by
  rw [sheetX, mul_pow, cos_sq',
    verticalStretch_sq (abs_le.2 ⟨by linarith [sin_sheetAngle_ge c], h⟩)]

theorem sheetX_of_lt (h : 3 / 5 < c) : sheetX c = -1 :=
  (sq_eq_one_iff.1 (sheetX_sq (by linarith [(sin_sheetAngle_of_lt h).2]))).resolve_left
    ((mul_neg_of_pos_of_neg (verticalStretch_pos _) (cos_sheetAngle_of_lt h)).trans one_pos).ne

theorem sheetX_of_lt_neg (h : c < -(3 / 5)) : sheetX c = 1 :=
  (pow_eq_one_iff_of_nonneg (mul_pos (verticalStretch_pos _)
    (cos_sheetAngle_of_lt_neg h)).le two_ne_zero).1
    (sheetX_sq (by linarith [(sin_sheetAngle_of_lt_neg h).2]))

/-! ### The annulus -/

/-- The distance by which the plat is below the outline. -/
def sheetDrop (c s : ℝ) : ℝ := outerSign c ^ 2 * (cos (armAngle s) + sin (sheetAngle c))

/-- The coordinate `y` between the plat, for `v = 0`, and the outline, for `v = 1`. -/
def sheetY (s v : ℝ) : ℝ := (1 - v) * armWidth s + v * (199 / 200 * roundedSign s)

/-- A point of the annulus between the plat, for `v = 0`, and the outline, for `v = 1`, before the
plane diffeomorphism; here `(c, s)` is a point of the unit circle. -/
def sheetPoint (c s v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sheetX c, sheetY s v, sin (sheetAngle c) - (1 - v) * sheetDrop c s]

theorem sheetDrop_nonneg (c s : ℝ) : 0 ≤ sheetDrop c s :=
  mul_nonneg (sq_nonneg _) (by linarith [lt_cos_armAngle s, sin_sheetAngle_ge c])

theorem sheetDrop_of_abs_le (h : |c| ≤ 3 / 5) : sheetDrop c s = 0 := by
  rw [sheetDrop, outerSign_of_abs_le h, zero_pow two_ne_zero, zero_mul]

theorem sheetDrop_abs (c s : ℝ) : sheetDrop c |s| = sheetDrop c s := by
  rw [sheetDrop, sheetDrop, cos_armAngle_abs]

theorem sheetY_neg (s v : ℝ) : sheetY (-s) v = -sheetY s v := by
  rw [sheetY, sheetY, armWidth_neg, roundedSign_neg]
  ring

theorem sheetY_pos (hv : v ∈ Icc (0 : ℝ) 1) (hs : 0 < s) : 0 < sheetY s v := by
  have h1 := lt_armWidth hs
  have h2 := roundedSign_pos hs
  rw [sheetY]
  nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 h1.le)]

theorem sheetY_abs (hv : v ∈ Icc (0 : ℝ) 1) (s : ℝ) : sheetY |s| v = |sheetY s v| := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [abs_of_neg h, sheetY_neg, abs_of_neg]
    linarith [sheetY_pos hv (neg_pos.2 h), sheetY_neg s v]
  · have h := sheetY_neg 0 v
    rw [neg_zero] at h
    rw [abs_zero, show sheetY 0 v = 0 by linarith, abs_zero]
  · rw [abs_of_pos h, abs_of_pos (sheetY_pos hv h)]

/-- Along its vertical parts the annulus is embedded. -/
theorem sheetPoint_ne_of_lt (hv : v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hst : t < s) (hs : s ≤ 4 / 5)
    (hc : 0 < outerSign c ^ 2) (hcd : outerSign c ^ 2 ≤ outerSign d ^ 2)
    (hd : sin (sheetAngle d) ≤ sin (sheetAngle c)) : sheetPoint c s v ≠ sheetPoint d t v := by
  intro h
  have h1 : sheetY s v = sheetY t v := congrArg (· 1) h
  have h2 : sin (sheetAngle c) - (1 - v) * sheetDrop c s =
      sin (sheetAngle d) - (1 - v) * sheetDrop d t := congrArg (· 2) h
  have h3 := strictMonoOn_roundedSign ⟨by linarith, by linarith⟩ ⟨by linarith, hs⟩ hst
  have h4 := mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 (monotone_armWidth hst.le))
  have h5 : v = 0 := by
    by_contra h0
    have := mul_pos (lt_of_le_of_ne hv.1 (Ne.symm h0)) (sub_pos.2 h3)
    rw [sheetY, sheetY] at h1
    linarith
  have h6 : cos (armAngle s) < cos (armAngle t) :=
    cos_lt_cos_of_nonneg_of_le_pi (armAngle_mem ht).1
      (by linarith [(armAngle_mem (ht.trans hst.le)).2, pi_gt_three])
      (mul_lt_mul_of_pos_left h3 (by norm_num))
  rw [h5, sub_zero, one_mul, one_mul, sheetDrop, sheetDrop] at h2
  have h7 := lt_cos_armAngle t
  have h8 := sin_sheetAngle_ge d
  nlinarith [mul_nonneg (sub_nonneg.2 hcd) (show 0 ≤ cos (armAngle t) + sin (sheetAngle d) by
    linarith), mul_nonneg (sub_nonneg.2 (outerSign_sq_le_one c)) (sub_nonneg.2 hd),
    mul_pos hc (sub_pos.2 h6)]

/-- Points of one half of the annulus with distinct parameters are distinct. -/
theorem sheetPoint_ne (hv : v ∈ Icc (0 : ℝ) 1) (hs : c ^ 2 + s ^ 2 = 1) (ht : d ^ 2 + t ^ 2 = 1)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hcd : c < d) : sheetPoint c s v ≠ sheetPoint d t v := by
  have hdc := mul_nonneg (sub_nonneg.2 hv.2) (sheetDrop_nonneg c s)
  have hdd := mul_nonneg (sub_nonneg.2 hv.2) (sheetDrop_nonneg d t)
  obtain ⟨mc1, mc2⟩ := sheetAngle_mem c
  obtain ⟨md1, md2⟩ := sheetAngle_mem d
  have hπ := pi_gt_three
  by_cases hc : c < -(3 / 5) ∧ d < -(3 / 5)
  · -- both run up over the feet `x = 1`
    have h1 := mul_outerSign_pos (lt_abs.2 (.inr (show 3 / 5 < -d by linarith [hc.2])))
    have h2 := monotone_outerSign hcd.le
    have h3 : outerSign d < 0 := by nlinarith
    exact (sheetPoint_ne_of_lt hv hs0 (lt_of_pow_lt_pow_left₀ 2 ht0 (by nlinarith))
      (by nlinarith) (by nlinarith) (by nlinarith) (sin_le_sin_of_le_of_le_pi_div_two (by linarith)
        (by linarith [(sheetAngle_of_lt_neg hc.2).2]) (monotone_sheetAngle hcd.le))).symm
  by_cases hd : 3 / 5 < c ∧ 3 / 5 < d
  · -- both run up over the feet `x = -1`
    have h1 := mul_outerSign_pos (lt_abs.2 (.inl hd.1))
    have h2 := monotone_outerSign hcd.le
    have h3 : 0 < outerSign c := by nlinarith
    refine sheetPoint_ne_of_lt hv ht0 (lt_of_pow_lt_pow_left₀ 2 hs0 (by nlinarith))
      (by nlinarith) (by nlinarith) (by nlinarith) ?_
    have h3 := sin_le_sin_of_le_of_le_pi_div_two (x := sheetAngle c - π) (y := sheetAngle d - π)
      (by linarith [(sheetAngle_of_lt hd.1).1]) (by linarith)
      (by linarith [monotone_sheetAngle hcd.le])
    rwa [sin_sub_pi, sin_sub_pi, neg_le_neg_iff] at h3
  intro h
  have h0 : sheetX c = sheetX d := congrArg (· 0) h
  have h2 : sin (sheetAngle c) - (1 - v) * sheetDrop c s =
      sin (sheetAngle d) - (1 - v) * sheetDrop d t := congrArg (· 2) h
  have hmono : sheetAngle c < sheetAngle d := sheetAngle_lt hcd
    (by by_contra! h'; exact hd ⟨by linarith, by linarith⟩)
    (by by_contra! h'; exact hc ⟨by linarith, by linarith⟩)
  rcases lt_or_ge c (-(3 / 5)) with hc' | hc'
  · rw [not_and, not_lt] at hc
    replace hc := hc hc'
    rcases lt_or_ge (3 / 5) d with hd' | hd'
    · linarith [sheetX_of_lt hd', sheetX_of_lt_neg hc']
    rw [sheetDrop_of_abs_le (c := d) (abs_le.2 ⟨hc, hd'⟩)] at h2
    rcases le_or_gt (sheetAngle d) (π / 2) with h3 | h3
    · have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h3 hmono
      linarith
    · have := mul_neg_of_pos_of_neg (verticalStretch_pos (sin (sheetAngle d)))
        (cos_neg_of_pi_div_two_lt_of_lt h3 (by linarith))
      linarith [sheetX_of_lt_neg hc', show sheetX d < 0 from this]
  rcases lt_or_ge (3 / 5) d with hd' | hd'
  · have hc'' : c ≤ 3 / 5 := by by_contra! h'; exact hd ⟨h', hd'⟩
    rw [sheetDrop_of_abs_le (c := c) (abs_le.2 ⟨hc', hc''⟩)] at h2
    have h3 := sin_sheetAngle_of_lt hd'
    have h4 : π < sheetAngle c := by
      by_contra! h'
      linarith [sin_nonneg_of_nonneg_of_le_pi (by linarith) h', h3.2]
    have h5 := sin_lt_sin_of_lt_of_le_pi_div_two (x := sheetAngle c - π) (y := sheetAngle d - π)
      (by linarith) (by linarith) (by linarith)
    rw [sin_sub_pi, sin_sub_pi] at h5
    linarith
  · rw [sheetDrop_of_abs_le (c := c) (abs_le.2 ⟨hc', by linarith⟩),
      sheetDrop_of_abs_le (c := d) (abs_le.2 ⟨by linarith, hd'⟩), mul_zero, sub_zero,
      sub_zero] at h2
    rw [sheetX, sheetX, h2] at h0
    have h3 := mul_left_cancel₀ (verticalStretch_pos _).ne' h0
    have h4 : cos (sheetAngle d - sheetAngle c) = 1 := by
      rw [cos_sub, h2, h3, ← sq, ← sq, cos_sq_add_sin_sq]
    have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h4
    linarith

/-- **The annulus is embedded.** -/
theorem sheetPoint_injective (hv : v ∈ Icc (0 : ℝ) 1) (hs : c ^ 2 + s ^ 2 = 1)
    (ht : d ^ 2 + t ^ 2 = 1) (h : sheetPoint c s v = sheetPoint d t v) : c = d ∧ s = t := by
  have h0 : sheetX c = sheetX d := congrArg (· 0) h
  have h1 : sheetY s v = sheetY t v := congrArg (· 1) h
  have h2 : sin (sheetAngle c) - (1 - v) * sheetDrop c s =
      sin (sheetAngle d) - (1 - v) * sheetDrop d t := congrArg (· 2) h
  have h3 : sheetPoint c |s| v = sheetPoint d |t| v := by
    simp only [sheetPoint, sheetY_abs hv, sheetDrop_abs, h0, h1, h2]
  have hc : c = d := by
    rcases lt_trichotomy c d with h4 | h4 | h4
    · exact absurd h3 (sheetPoint_ne hv (by rwa [sq_abs]) (by rwa [sq_abs]) (abs_nonneg s)
        (abs_nonneg t) h4)
    · exact h4
    · exact absurd h3.symm (sheetPoint_ne hv (by rwa [sq_abs]) (by rwa [sq_abs]) (abs_nonneg t)
        (abs_nonneg s) h4)
  refine ⟨hc, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show s ^ 2 = t ^ 2 by rw [hc] at hs; linarith) with h4 | h4
  · exact h4
  · have h5 : t = 0 := by
      by_contra h6
      have := sheetY_pos hv (abs_pos.2 h6)
      rw [sheetY_abs hv, abs_pos] at this
      rw [h4, sheetY_neg] at h1
      exact this (by linarith)
    rw [h4, h5, neg_zero]

end Canon.PlatModel

end
