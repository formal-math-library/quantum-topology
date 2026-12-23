/-
The speed of the lines which bend to a slit.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlotLines
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The speed of the lines beside a slit

The lines beside a slit are studied outside the hole, before they reach the slit.  There they depend
smoothly on the label and the height, they are ordered from the left to the right, and they move
away from the slit when they go up.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsSlotPoint ε X η`: the line `X` has not ended above the height
  `η` and is outside the hole.

## Main results

* `IsSlotPoint.hasDerivAt`, `IsSlotPoint.exists_hasDerivAt`: the derivatives in the height and the
  label.
* `IsSlotPoint.contDiffAt`: it is smooth.
-/

open scoped ContDiff Topology
open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The line `X` has not ended above the height `η ≥ -ε⁻¹`, it is outside the hole there, and not at
the lowest point of the hole. -/
structure IsSlotPoint (ε X η : ℝ) : Prop where
  gap_nonneg : 0 ≤ 1 + slotGap ε X η
  one_le : 1 ≤ slotRoot ε X η ^ 2 + η ^ 2
  height_le : -1 ≤ ε * η
  ne_base : ¬ (slotRoot ε X η = 0 ∧ η = -1)

theorem ramp_pos {v : ℝ} (hv : 0 < v) : 0 < ramp v :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (smoothTransition.continuous.intervalIntegrable _ _)
    (fun _ ht => smoothTransition.pos_of_pos ht.1) hv

/-- Above the middle of the hole the lines are vertical. -/
theorem slotWidth_of_ge {η : ℝ} (h : 1 / 2 ≤ η) : slotWidth η = 0 := by
  rw [slotWidth, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
  norm_num

theorem slotWidth_pos {η : ℝ} (h : η < 1 / 2) : 0 < slotWidth η := by
  rw [slotWidth]
  rcases le_or_gt (-4 / 3) η with h1 | h1
  · rw [ramp_of_nonpos (v := -4 / 3 - η) (by linarith), sub_zero]
    have := ramp_pos (v := 1 - 2 * η) (by linarith)
    positivity
  · have h2 := sub_one_le_ramp (1 - 2 * η)
    have h3 := ramp_le (v := -4 / 3 - η) (by linarith)
    linarith

theorem slotWidth_nonneg (η : ℝ) : 0 ≤ slotWidth η :=
  (lt_or_ge η (1 / 2)).elim (fun h => (slotWidth_pos h).le) fun h => (slotWidth_of_ge h).ge

theorem slotWidth_le (η : ℝ) : slotWidth η ≤ 17 / 2 := by
  rw [slotWidth]
  have h1 := ramp_nonneg (-4 / 3 - η)
  rcases le_or_gt (1 - 2 * η) 0 with h | h
  · rw [ramp_of_nonpos h]
    linarith
  · have h2 := ramp_le h.le
    rcases le_or_gt (-4 / 3) η with h3 | h3
    · linarith
    · linarith [sub_one_le_ramp (-4 / 3 - η)]

theorem hasDerivAt_slotWidth (η : ℝ) : HasDerivAt slotWidth
    (-(3 * (smoothTransition (1 - 2 * η) - smoothTransition (-4 / 3 - η)))) η := by
  have h1 := (hasDerivAt_ramp (1 - 2 * η)).comp η (((hasDerivAt_id' η).const_mul 2).const_sub 1)
  have h2 := (hasDerivAt_ramp (-4 / 3 - η)).comp η ((hasDerivAt_id' η).const_sub (-4 / 3))
  exact ((h1.div_const 2).sub h2 |>.const_mul 3).congr_deriv (by ring)

theorem hasDerivAt_slotSlack (ε η : ℝ) :
    HasDerivAt (slotSlack ε) (-(ε * smoothTransition (-1 - η))) η :=
  (((hasDerivAt_ramp (-1 - η)).comp η ((hasDerivAt_id' η).const_sub (-1))).const_mul
    ε).congr_deriv (by ring)

theorem slotSlack_of_ge {ε η : ℝ} (h : -1 ≤ η) : slotSlack ε η = 0 := by
  rw [slotSlack, ramp_of_nonpos (by linarith), mul_zero]

theorem slotRoot_of_ge {ε X η : ℝ} (h : 1 / 2 ≤ η) : slotRoot ε X η = |X| := by
  rw [slotRoot, slotWidth_of_ge h, slotSlack_of_ge (by linarith), mul_zero, sub_zero, sub_zero,
    Real.sqrt_sq_eq_abs]

theorem slotCut_nonneg (X : ℝ) : 0 ≤ slotCut X :=
  smoothTransition.nonneg _

theorem slotCut_le_one (X : ℝ) : slotCut X ≤ 1 :=
  smoothTransition.le_one _

theorem slotCut_of_le {X : ℝ} (h : X ^ 2 ≤ 25) : slotCut X = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The lines far from the slit stay away from it. -/
theorem lt_sub_slotCut_mul {X : ℝ} (h : 25 < X ^ 2) (η : ℝ) :
    16 < X ^ 2 - slotCut X * slotWidth η := by
  have h1 := mul_le_mul_of_nonneg_right (slotCut_le_one X) (slotWidth_nonneg η)
  linarith [slotWidth_le η]

theorem slotSpeed_nonneg {ε X η : ℝ} (hε : 0 < ε) : 0 ≤ slotSpeed ε X η := by
  refine mul_nonneg (slotCut_nonneg X) (add_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.2 ?_)) (by positivity)) (mul_nonneg hε.le (smoothTransition.nonneg _)))
  rcases le_or_gt η (7 / 3) with h | h
  · exact smoothTransition.monotone (by linarith)
  · rw [smoothTransition.zero_of_nonpos (by linarith)]
    exact smoothTransition.nonneg _

theorem slotSpeed_le {ε X η : ℝ} (hε : 0 < ε) (h : η ≤ -3) : slotSpeed ε X η ≤ ε := by
  rw [slotSpeed, smoothTransition.one_of_one_le (x := 1 - 2 * η) (by linarith),
    smoothTransition.one_of_one_le (x := -4 / 3 - η) (by linarith),
    smoothTransition.one_of_one_le (x := -1 - η) (by linarith), sub_self, mul_zero, zero_div,
    zero_add, mul_one]
  exact mul_le_of_le_one_left hε.le (slotCut_le_one X)

namespace IsSlotPoint

variable {ε X η : ℝ}

/-- Below the middle of the hole the root is not taken of zero. -/
theorem cases (h : IsSlotPoint ε X η) (hε : 0 < ε) :
    1 / 2 < η ∨ X ≠ 0 ∧ 0 < X ^ 2 - slotCut X * slotWidth η := by
  refine (lt_or_ge (1 / 2) η).imp_right fun hη => ?_
  have key : 0 < X ^ 2 - slotCut X * slotWidth η := by
    rcases le_or_gt (X ^ 2) 25 with hX | hX
    · have h1 := h.gap_nonneg
      have h2 := h.one_le
      have h3 := h.ne_base
      rw [slotGap, slotCut_of_le hX] at h1
      rw [slotRoot, slotCut_of_le hX] at h2 h3
      rw [slotCut_of_le hX]
      by_contra hc
      rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hc), one_mul, zero_sub] at h2 h3
      rcases lt_or_ge η (-1) with h4 | h4
      · have h5 := mul_pos hε (ramp_pos (v := -1 - η) (by linarith))
        rw [smoothTransition.zero_of_nonpos (x := 2 * η) (by linarith), slotSlack] at h1
        nlinarith
      · rw [slotSlack_of_ge h4] at h2 h3
        exact h3 ⟨neg_zero, by nlinarith⟩
    · linarith [lt_sub_slotCut_mul hX η]
  refine ⟨?_, key⟩
  rintro rfl
  have := mul_nonneg (slotCut_nonneg 0) (slotWidth_nonneg η)
  linarith

/-- The distance from the slit is not negative. -/
theorem slotRoot_nonneg (h : IsSlotPoint ε X η) (hε : 0 < ε) : 0 ≤ slotRoot ε X η := by
  rcases lt_or_ge η (-1) with h1 | h1
  · have h2 : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
    refine sub_nonneg.2 (Real.le_sqrt_of_sq_le ?_)
    rcases le_or_gt (X ^ 2) 25 with hX | hX
    · have h3 := h.gap_nonneg
      rw [slotGap, slotCut_of_le hX, smoothTransition.zero_of_nonpos (x := 2 * η) (by linarith)]
        at h3
      rw [slotCut_of_le hX]
      linarith
    · have h3 : slotSlack ε η ≤ 1 := by
        have h4 := mul_le_mul_of_nonneg_left (ramp_le (v := -1 - η) (by linarith)) hε.le
        have h5 := h.height_le
        rw [slotSlack]
        linarith
      have h4 : slotCut X * slotSlack ε η ≤ 1 :=
        mul_le_one₀ (slotCut_le_one X) h2 h3
      have h5 := mul_nonneg (slotCut_nonneg X) h2
      nlinarith [lt_sub_slotCut_mul hX η]
  · rw [slotRoot, slotSlack_of_ge h1, mul_zero, sub_zero]
    exact Real.sqrt_nonneg _

/-- **The speed of a line** when it goes up. -/
theorem hasDerivAt (h : IsSlotPoint ε X η) (hε : 0 < ε) :
    HasDerivAt (fun η => slotRoot ε X η) (slotSpeed ε X η) η := by
  rcases h.cases hε with hη | ⟨-, hX⟩
  · have h1 : slotSpeed ε X η = 0 := by
      rw [slotSpeed, smoothTransition.zero_of_nonpos (x := 1 - 2 * η) (by linarith),
        smoothTransition.zero_of_nonpos (x := -4 / 3 - η) (by linarith),
        smoothTransition.zero_of_nonpos (x := -1 - η) (by linarith)]
      simp
    rw [h1]
    refine (hasDerivAt_const η |X|).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hη] with t ht using slotRoot_of_ge (le_of_lt ht)
  · refine (((((hasDerivAt_slotWidth η).const_mul (slotCut X)).const_sub (X ^ 2)).sqrt hX.ne').sub
      ((hasDerivAt_slotSlack ε η).const_mul (slotCut X))).congr_deriv ?_
    rw [slotSpeed]
    ring

/-- **The lines are ordered** from the left to the right. -/
theorem exists_hasDerivAt (h : IsSlotPoint ε X η) (hε : 0 < ε) :
    ∃ d, 0 < d ∧ HasDerivAt (fun X => SignType.sign X * slotRoot ε X η) d X := by
  rcases h.cases hε with hη | ⟨hX0, hX⟩
  · refine ⟨1, one_pos, ?_⟩
    simp only [slotRoot_of_ge hη.le, sign_mul_abs]
    exact hasDerivAt_id' X
  · set c := deriv smoothTransition ((81 - X ^ 2) / 56)
    have hc : 0 ≤ c := smoothTransition.monotone.deriv_nonneg
    have h1 : HasDerivAt slotCut (-(c * X / 28)) X :=
      (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp X
        (((hasDerivAt_pow 2 X).const_sub 81).div_const 56)).congr_deriv (by simp [c]; ring)
    have h2 := ((((hasDerivAt_pow 2 X).sub (h1.mul_const (slotWidth η))).sqrt hX.ne').sub
      (h1.mul_const (slotSlack ε η))).const_mul (SignType.sign X : ℝ)
    have h3 : 0 < |X| := abs_pos.2 hX0
    have h4 : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
    have h5 := slotWidth_nonneg η
    have h6 := Real.sqrt_pos.2 hX
    refine ⟨(2 * |X| + c * |X| / 28 * slotWidth η) /
      (2 * √(X ^ 2 - slotCut X * slotWidth η)) + c * |X| / 28 * slotSlack ε η, by positivity,
      (h2.congr_deriv ?_).congr_of_eventuallyEq ?_⟩
    · rw [← sign_mul_self X, Pi.sub_apply]
      push_cast
      ring
    · rcases lt_or_gt_of_ne hX0 with h3 | h3
      · filter_upwards [Iio_mem_nhds h3] with t ht
        rw [sign_neg h3, sign_neg ht]
        rfl
      · filter_upwards [Ioi_mem_nhds h3] with t ht
        rw [sign_pos h3, sign_pos ht]
        rfl

end IsSlotPoint

theorem contDiff_slotCut : ContDiff ℝ ∞ slotCut :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_slotWidth : ContDiff ℝ ∞ slotWidth := by
  have h1 : ContDiff ℝ ∞ fun η : ℝ => ramp (1 - 2 * η) := contDiff_ramp.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun η : ℝ => ramp (-4 / 3 - η) := contDiff_ramp.comp (by fun_prop)
  exact contDiff_const.mul ((h1.div_const 2).sub h2)

theorem contDiff_slotSlack (ε : ℝ) : ContDiff ℝ ∞ (slotSlack ε) :=
  contDiff_const.mul (contDiff_ramp.comp (by fun_prop))

namespace IsSlotPoint

variable {ε X η : ℝ}

/-- The distance from the slit is smooth away from the axis. -/
theorem contDiffAt_slotRoot (hX : 0 < X ^ 2 - slotCut X * slotWidth η) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => slotRoot ε z.1 z.2) (X, η) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => slotCut z.1 := contDiff_slotCut.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => slotWidth z.2 := contDiff_slotWidth.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => slotSlack ε z.2 :=
    (contDiff_slotSlack ε).comp contDiff_snd
  exact (((contDiff_fst.pow 2).sub (h1.mul h2)).contDiffAt.sqrt hX.ne').sub (h1.mul h3).contDiffAt

/-- The first coordinate of the lines is smooth. -/
theorem contDiffAt (h : IsSlotPoint ε X η) (hε : 0 < ε) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => SignType.sign z.1 * slotRoot ε z.1 z.2) (X, η) := by
  rcases h.cases hε with hη | ⟨hX0, hX⟩
  · refine contDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hη)] with z hz
    rw [slotRoot_of_ge (le_of_lt hz), sign_mul_abs]
  · refine ((contDiffAt_const (c := (SignType.sign X : ℝ))).mul
      (contDiffAt_slotRoot (ε := ε) hX)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually
      ((continuousAt_sign_of_ne_zero hX0).eventually (mem_nhds_discrete.2 rfl))] with z hz
    rw [show SignType.sign X = SignType.sign z.1 from hz]

/-- The way by which the lines come nearer to the slit is smooth. -/
theorem contDiffAt_drop (h : IsSlotPoint ε X η) (hε : 0 < ε) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => |z.1| - slotRoot ε z.1 z.2) (X, η) := by
  rcases h.cases hε with hη | ⟨hX0, hX⟩
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hη)] with z hz
    rw [slotRoot_of_ge (le_of_lt hz), sub_self]
  · exact ((contDiffAt_abs hX0).comp (X, η) contDiffAt_fst).sub (contDiffAt_slotRoot hX)

end IsSlotPoint

end FurtherProofs.KuperbergHennings

end
