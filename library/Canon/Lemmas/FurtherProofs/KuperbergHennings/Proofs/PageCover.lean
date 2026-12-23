/-
The lines of the page with holes fill the page without the slits.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageBend
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.RayLines

/-!
# The lines of the page with holes fill the page

Through each inner point of the page which is not on a slit below a hole goes exactly one line which
has not ended above the point.

## Main results

* `FurtherProofs.KuperbergHennings.eq_of_linePos_eq`: different lines do not meet.
* `FurtherProofs.KuperbergHennings.exists_linePos_eq`: the lines fill the page without the slits.
-/

open Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {ε X X' η : ℝ}

/-! ### Beside one hole -/

/-- The distance of a line from the slit increases with the distance of its label. -/
theorem slotRoot_lt_slotRoot (hε : 0 < ε) (h : |X| < |X'|)
    (hX : 0 ≤ X ^ 2 - slotCut X * slotWidth η) : slotRoot ε X η < slotRoot ε X' η := by
  have h1 := sq_lt_sq.2 h
  have h2 : slotCut X' ≤ slotCut X := smoothTransition.monotone (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (slotWidth_nonneg η)
  have h4 : slotCut X' * slotSlack ε η ≤ slotCut X * slotSlack ε η :=
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hε.le (ramp_nonneg _))
  have h5 := Real.sqrt_lt_sqrt hX
    (show X ^ 2 - slotCut X * slotWidth η < X' ^ 2 - slotCut X' * slotWidth η by linarith)
  rw [slotRoot, slotRoot]
  linarith

theorem slotSlack_le_one (hε : 0 < ε) (h : -1 ≤ ε * η) : slotSlack ε η ≤ 1 := by
  rcases le_or_gt (-1) η with h1 | h1
  · rw [slotSlack_of_ge h1]
    exact zero_le_one
  · have h2 := mul_le_mul_of_nonneg_left (ramp_le (v := -1 - η) (by linarith)) hε.le
    rw [slotSlack]
    linarith

/-- A line which has not ended does not touch the slit. -/
theorem IsSlotPoint.slotRoot_pos (h : IsSlotPoint ε X η) (hε : 0 < ε)
    (hg : 0 < 1 + slotGap ε X η) (hX : X ≠ 0) : 0 < slotRoot ε X η := by
  rcases h.cases hε with h1 | ⟨-, h1⟩
  · rw [slotRoot_of_ge h1.le]
    exact abs_pos.2 hX
  rcases le_or_gt (-1) η with h2 | h2
  · rw [slotRoot, slotSlack_of_ge h2, mul_zero, sub_zero]
    exact Real.sqrt_pos.2 h1
  have h3 : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
  refine sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)
  rcases le_or_gt (X ^ 2) 25 with h4 | h4
  · rw [slotGap, slotCut_of_le h4, smoothTransition.zero_of_nonpos (by linarith)] at hg
    rw [slotCut_of_le h4]
    linarith
  · have h5 := lt_sub_slotCut_mul h4 η
    have h6 := slotSlack_le_one hε h.height_le
    have h7 := mul_le_one₀ (slotCut_le_one X) h3 h6
    nlinarith [mul_nonneg (slotCut_nonneg X) h3]

/-- Different lines do not meet beside a hole. -/
theorem IsSlotPoint.eq_of_slotBend_eq (h : IsSlotPoint ε X η) (h' : IsSlotPoint ε X' η)
    (hε : 0 < ε) (hg : 0 < 1 + slotGap ε X η) (hg' : 0 < 1 + slotGap ε X' η)
    (e : slotBend ε X η = slotBend ε X' η) : X = X' := by
  rcases le_or_gt (1 / 2) η with h1 | h1
  · rwa [slotBend_of_straight (Or.inr h1), slotBend_of_straight (Or.inr h1)] at e
  obtain ⟨h2, h3⟩ := (h.cases hε).resolve_left h1.not_gt
  obtain ⟨h2', h3'⟩ := (h'.cases hε).resolve_left h1.not_gt
  have h4 := h.slotRoot_pos hε hg h2
  have h4' := h'.slotRoot_pos hε hg' h2'
  have key : slotRoot ε X η = slotRoot ε X' η → |X| = |X'| := fun h5 => by
    rcases lt_trichotomy |X| |X'| with h6 | h6 | h6
    · exact absurd h5 (slotRoot_lt_slotRoot hε h6 h3.le).ne
    · exact h6
    · exact absurd h5 (slotRoot_lt_slotRoot hε h6 h3'.le).ne'
  rw [slotBend, slotBend] at e
  rcases lt_or_gt_of_ne h2 with h5 | h5 <;> rcases lt_or_gt_of_ne h2' with h6 | h6
  · have h7 := key (by simpa [sign_neg h5, sign_neg h6] using e)
    rwa [abs_of_neg h5, abs_of_neg h6, neg_inj] at h7
  · simp only [sign_neg h5, sign_pos h6, SignType.coe_neg_one, SignType.coe_one] at e
    linarith
  · simp only [sign_pos h5, sign_neg h6, SignType.coe_neg_one, SignType.coe_one] at e
    linarith
  · have h7 := key (by simpa [sign_pos h5, sign_pos h6] using e)
    rwa [abs_of_pos h5, abs_of_pos h6] at h7

/-- Beside a hole the lines fill the plane without the slit. -/
theorem exists_slotBend_eq {b : ℝ} (hε : 0 < ε) (hη : -1 ≤ ε * η) (hb : |b| ≤ 10)
    (h : b = 0 → 1 / 2 ≤ η) : ∃ X, |X| ≤ 10 ∧ slotBend ε X η = b ∧ 0 < 1 + slotGap ε X η := by
  rcases le_or_gt (1 / 2) η with h1 | h1
  · refine ⟨b, hb, slotBend_of_straight (Or.inr h1), ?_⟩
    rw [slotGap, slotWidth_of_ge h1, slotSlack_of_ge (by linarith),
      smoothTransition.one_of_one_le (by linarith)]
    have := slotCut_nonneg b
    nlinarith [mul_nonneg this (sq_nonneg b)]
  have hb0 : 0 < |b| := abs_pos.2 fun h2 => h1.not_ge (h h2)
  have hs : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
  have hcont : Continuous fun X => slotRoot ε X η :=
    (((continuous_pow 2).sub (contDiff_slotCut.continuous.mul continuous_const)).sqrt).sub
      (contDiff_slotCut.continuous.mul continuous_const)
  have h0 : slotRoot ε 0 η ≤ 0 := by
    have h2 := mul_nonneg (slotCut_nonneg 0) (slotWidth_nonneg η)
    rw [slotRoot, Real.sqrt_eq_zero_of_nonpos (by linarith), zero_sub]
    exact neg_nonpos.2 (mul_nonneg (slotCut_nonneg 0) hs)
  have h10 : slotRoot ε 10 η = 10 := by
    rw [slotRoot_of_straight (Or.inl (by norm_num [abs_of_pos])), abs_of_pos (by norm_num)]
  obtain ⟨X, hX, hXb⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 10 by norm_num) hcont.continuousOn
    ⟨h0.trans hb0.le, hb.trans_eq h10.symm⟩
  simp only at hXb
  have hX0 : 0 < X := hX.1.lt_of_ne fun h2 => by
    rw [← h2] at hXb
    linarith
  have hg : 0 < 1 + slotGap ε X η := by
    have h2 : 0 ≤ smoothTransition (2 * η) := smoothTransition.nonneg _
    rcases le_or_gt (X ^ 2) 25 with h3 | h3
    · have h4 := hXb ▸ hb0
      rw [slotRoot, slotCut_of_le h3, one_mul, one_mul, sub_pos, Real.lt_sqrt hs] at h4
      rw [slotGap, slotCut_of_le h3]
      linarith
    · have h4 := slotSlack_le_one hε hη
      have h5 := slotWidth_le η
      have h6 : 0 ≤ X ^ 2 - slotWidth η - slotSlack ε η ^ 2 + 2 * smoothTransition (2 * η) - 1 := by
        nlinarith
      rw [slotGap]
      linarith [mul_nonneg (slotCut_nonneg X) h6]
  rcases le_total 0 b with h2 | h2
  · refine ⟨X, abs_le.2 ⟨by linarith, hX.2⟩, ?_, hg⟩
    rw [slotBend, sign_pos hX0, hXb, abs_of_nonneg h2, SignType.coe_one, one_mul]
  · refine ⟨-X, abs_le.2 ⟨by linarith [hX.2], by linarith⟩, ?_, ?_⟩
    · rw [slotBend, sign_neg (neg_neg_of_pos hX0), show slotRoot ε (-X) η = slotRoot ε X η by
        simp [slotRoot, slotCut], hXb, abs_of_nonpos h2, SignType.coe_neg_one, neg_mul_neg, one_mul]
    · rwa [show slotGap ε (-X) η = slotGap ε X η by simp [slotGap, slotCut]]

/-! ### The page -/

private theorem abs_lt_one_and {x y : ℝ} (hf : discFun n ⟨x, y⟩ < 0) :
    |y| < 1 ∧ ∀ k, 1 < slotPos n k x ^ 2 + (y / holeRadius n) ^ 2 := by
  obtain ⟨h1, h2⟩ := discFun_neg_iff.1 hf
  refine ⟨(Complex.abs_im_le_norm ⟨x, y⟩).trans_lt h1, fun k => ?_⟩
  rw [← norm_expand_sub_eq]
  nlinarith [h2 k]

private theorem isSlotPoint_of_near {k : Fin n} {l y : ℝ}
    (hk : |slotPos n k (rayPos (l, y))| ≤ 10) (h : 0 < lineGap n (l, y))
    (hf : discFun n ⟨linePos n (l, y), y⟩ < 0) :
    IsSlotPoint (holeRadius n) (slotPos n k (rayPos (l, y))) (y / holeRadius n) := by
  obtain ⟨h1, h2⟩ := abs_lt_one_and hf
  have h3 : 1 < slotRoot (holeRadius n) (slotPos n k (rayPos (l, y))) (y / holeRadius n) ^ 2 +
      (y / holeRadius n) ^ 2 :=
    (h2 k).trans_le (add_le_add_left (by
      rw [slotPos_linePos_of_near hk]
      exact slotBend_sq_le _ _ _) _)
  rw [lineGap_of_near hk] at h
  refine ⟨h.le, h3.le, ?_, fun h4 => ?_⟩
  · rw [mul_div_cancel₀ _ (holeRadius_pos n).ne']
    exact (abs_lt.1 h1).1.le
  · rw [h4.1, h4.2] at h3
    norm_num at h3

/-- The lines beside a hole stay beside it. -/
private theorem abs_slotPos_linePos_le {k : Fin n} {l y : ℝ}
    (hk : |slotPos n k (rayPos (l, y))| ≤ 9) (h : 0 < lineGap n (l, y))
    (hf : discFun n ⟨linePos n (l, y), y⟩ < 0) : |slotPos n k (linePos n (l, y))| ≤ 9 := by
  have hk' := hk.trans (by norm_num : (9 : ℝ) ≤ 10)
  have h1 := (isSlotPoint_of_near hk' h hf).slotRoot_nonneg (holeRadius_pos n)
  rw [slotPos_linePos_of_near hk']
  refine le_trans (abs_le_of_sq_le_sq (slotBend_sq_le _ _ _) h1) (le_trans ?_ hk)
  have h2 := Real.sqrt_le_sqrt (sub_le_self (slotPos n k (rayPos (l, y)) ^ 2)
    (mul_nonneg (slotCut_nonneg (slotPos n k (rayPos (l, y))))
      (slotWidth_nonneg (y / holeRadius n))))
  rw [Real.sqrt_sq_eq_abs] at h2
  exact (sub_le_self _ (mul_nonneg (slotCut_nonneg _)
    (mul_nonneg (holeRadius_pos n).le (ramp_nonneg _)))).trans h2

private theorem eq_of_near {l l' y : ℝ} {k : Fin n} (hk : |slotPos n k (rayPos (l, y))| ≤ 9)
    (hk' : y ≤ 1 / 200) (hy : y < 1) (h : 0 < lineGap n (l, y))
    (h' : 0 < lineGap n (l', y)) (hf : discFun n ⟨linePos n (l, y), y⟩ < 0)
    (e : linePos n (l, y) = linePos n (l', y)) : l = l' := by
  have h1 := abs_slotPos_linePos_le hk h hf
  rcases near_or_isStraight n (l', y) with ⟨j, hj, -⟩ | hs
  · have h2 := abs_slotPos_linePos_le hj h' (e ▸ hf)
    obtain rfl : j = k := by
      by_contra hjk
      have := lt_abs_slotPos hjk (h1.trans (by norm_num))
      rw [e] at this
      linarith
    have h3 := hk.trans (by norm_num : (9 : ℝ) ≤ 10)
    have h4 := hj.trans (by norm_num : (9 : ℝ) ≤ 10)
    refine (strictMono_rayPos hy).injective ?_
    rw [eq_add_slotPos j (rayPos (l, y)), eq_add_slotPos j (rayPos (l', y)),
      (isSlotPoint_of_near h3 h hf).eq_of_slotBend_eq (isSlotPoint_of_near h4 h' (e ▸ hf))
        (holeRadius_pos n) (lineGap_of_near h3 ▸ h) (lineGap_of_near h4 ▸ h')
        (by rw [← slotPos_linePos_of_near h3, ← slotPos_linePos_of_near h4, e])]
  · rw [e, hs.linePos_eq] at h1
    exact (hs.elim (fun h2 => (h2 k).not_ge h1) fun h2 => h2.not_ge hk').elim

/-- Different lines do not meet before they end. -/
theorem eq_of_linePos_eq {l l' y : ℝ} (hy : y < 1) (h : 0 < lineGap n (l, y))
    (h' : 0 < lineGap n (l', y)) (hf : discFun n ⟨linePos n (l, y), y⟩ < 0)
    (e : linePos n (l, y) = linePos n (l', y)) : l = l' := by
  rcases near_or_isStraight n (l, y) with ⟨k, hk, hk'⟩ | hs
  · exact eq_of_near hk hk' hy h h' hf e
  rcases near_or_isStraight n (l', y) with ⟨k, hk, hk'⟩ | hs'
  · exact (eq_of_near hk hk' hy h' h (e ▸ hf) e.symm).symm
  · exact (strictMono_rayPos hy).injective (hs.linePos_eq.symm.trans (e.trans hs'.linePos_eq))

/-- **The lines fill the page** without the slits below the holes. -/
theorem exists_linePos_eq {x y : ℝ} (hf : discFun n ⟨x, y⟩ < 0)
    (hs : ∀ k, x = holeCentre n k → 0 ≤ y) :
    y < 1 ∧ ∃ l, 0 < lineGap n (l, y) ∧ linePos n (l, y) = x := by
  obtain ⟨h1, h2⟩ := abs_lt_one_and hf
  have hy := (abs_lt.1 h1).2
  refine ⟨hy, ?_⟩
  by_cases hk : ∃ k : Fin n, |slotPos n k x| ≤ 9
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨X, hX, hXb, hg⟩ := exists_slotBend_eq (ε := holeRadius n) (η := y / holeRadius n)
      (holeRadius_pos n) (by
        rw [mul_div_cancel₀ _ (holeRadius_pos n).ne']
        exact (abs_lt.1 h1).1.le) (hk.trans (by norm_num)) fun h3 => by
        have h4 := hs k (by rw [eq_add_slotPos k x, h3, mul_zero, add_zero])
        have h5 := h2 k
        rw [h3, zero_pow two_ne_zero, zero_add] at h5
        nlinarith [div_nonneg h4 (holeRadius_pos n).le]
    obtain ⟨l, hl⟩ := surjective_rayPos hy (holeCentre n k + holeRadius n * X)
    simp only at hl
    have h3 : slotPos n k (rayPos (l, y)) = X := by
      rw [hl, slotPos, add_sub_cancel_left, mul_div_cancel_left₀ _ (holeRadius_pos n).ne']
    refine ⟨l, ?_, ?_⟩
    · rwa [lineGap_of_near (k := k) (h3 ▸ hX), h3]
    · rw [linePos_of_near (k := k) (h3 ▸ hX), h3, hXb, ← eq_add_slotPos]
  · push Not at hk
    obtain ⟨l, hl⟩ := surjective_rayPos hy x
    simp only at hl
    have h3 : IsStraight n (l, y) := Or.inl (hl ▸ hk)
    exact ⟨l, one_pos.trans_le h3.one_le_lineGap, h3.linePos_eq.trans hl⟩

end FurtherProofs.KuperbergHennings

end
