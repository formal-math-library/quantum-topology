/-
The lines of the page with holes end on the slits below the holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineSmooth
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageCover

/-!
# The lines of the page end on the slits

The bent lines of the page reach the slit below a hole exactly where `lineGap` vanishes, and near
the highest point of the page they are straight.

## Main results

* `FurtherProofs.KuperbergHennings.exists_of_lineGap_eq_zero`, `nonneg_of_lineGap_pos`: the sign
  of `lineGap` tells when the lines reach a slit.
* `FurtherProofs.KuperbergHennings.line_of_round`: the lines near the highest point.
-/

open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- Beside a slit the lines end on it. -/
theorem slotRoot_eq_zero {ε X η : ℝ} (hε : 0 < ε) (h : -1 ≤ ε * η) (hg : 1 + slotGap ε X η = 0) :
    slotRoot ε X η = 0 := by
  have h₁ : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
  have h₂ := smoothTransition.nonneg (2 * η)
  rcases le_or_gt (X ^ 2) 25 with hX | hX
  · rw [slotGap, slotCut_of_le hX] at hg
    rw [slotRoot, slotCut_of_le hX, one_mul, one_mul,
      show X ^ 2 - slotWidth η = slotSlack ε η ^ 2 - 2 * smoothTransition (2 * η) by linarith]
    rcases le_total η 0 with h₃ | h₃
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero, Real.sqrt_sq h₁,
        sub_self]
    · rw [slotSlack_of_ge (by linarith), Real.sqrt_eq_zero_of_nonpos (by linarith), sub_zero]
  · have h₃ : 0 ≤ X ^ 2 - slotWidth η - slotSlack ε η ^ 2 + 2 * smoothTransition (2 * η) - 1 := by
      nlinarith [slotSlack_le_one hε h, slotWidth_le η]
    rw [slotGap] at hg
    linarith [mul_nonneg (slotCut_nonneg X) h₃]

/-- **The lines end on the slits** which go down from the holes. -/
theorem exists_of_lineGap_eq_zero {q : ℝ × ℝ} (hg : lineGap n q = 0)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) : ∃ k, linePos n q = holeCentre n k ∧ q.2 < 0 := by
  rcases near_or_isStraight n q with ⟨k, hk, -⟩ | h
  · replace hk := hk.trans (by norm_num : (9 : ℝ) ≤ 10)
    have hε := holeRadius_pos n
    obtain ⟨h₁, h₂⟩ := discFun_nonpos_iff.1 hf
    rw [lineGap_of_near hk] at hg
    have h₃ : slotPos n k (linePos n q) = 0 := by
      rw [slotPos_linePos_of_near hk, slotBend, slotRoot_eq_zero hε _ hg, mul_zero]
      rw [mul_div_cancel₀ _ hε.ne']
      exact (abs_le.1 ((Complex.abs_im_le_norm _).trans h₁)).1
    refine ⟨k, by rw [eq_add_slotPos k (linePos n q), h₃, mul_zero, add_zero], ?_⟩
    by_contra! hq
    have h₄ := norm_expand_sub_eq k (linePos n q) q.2
    have h₅ : 1 ≤ q.2 / holeRadius n := by
      rw [h₃] at h₄
      nlinarith [h₂ k, div_nonneg hq hε.le]
    rw [slotGap, slotWidth_of_ge (by linarith), slotSlack_of_ge (by linarith),
      smoothTransition.one_of_one_le (by linarith)] at hg
    nlinarith [slotCut_nonneg (slotPos n k (rayPos q)), sq_nonneg (slotPos n k (rayPos q))]
  · linarith [h.one_le_lineGap]

/-- Before they end, the lines do not meet the slits. -/
theorem nonneg_of_lineGap_pos {q : ℝ × ℝ} (hg : 0 < lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ < 0) {k : Fin n} (e : linePos n q = holeCentre n k) :
    0 ≤ q.2 := by
  by_contra! hq
  have hε := holeRadius_pos n
  have h₁ : slotPos n k (linePos n q) = 0 := by rw [slotPos, e, sub_self, zero_div]
  rcases near_or_isStraight n q with ⟨j, hj, -⟩ | h
  · have hj' := hj.trans (by norm_num : (9 : ℝ) ≤ 10)
    have h₂ := isSlotPoint_of_near hj' hg.le hf.le fun ⟨i, hi⟩ => by
      rw [show linePos n q = holeCentre n i from congrArg (· 0) hi,
        show q.2 = -holeRadius n from congrArg (· 1) hi] at hf
      have h₂ := (discFun_line_neg_iff.1 hf).1
      rw [abs_neg, abs_of_pos hε] at h₂
      exact lt_irrefl _ h₂
    have h₃ := (h₂.cases hε).resolve_left (by linarith [div_neg_of_neg_of_pos hq hε])
    have h₄ := h₂.slotRoot_pos hε (hg.trans_eq (lineGap_of_near hj')) h₃.1
    have h₅ := slotBend_sq (ε := holeRadius n) (η := q.2 / holeRadius n) (Or.inl h₃.1)
    rw [← slotPos_linePos_of_near hj'] at h₅
    rcases eq_or_ne j k with rfl | hjk
    · rw [h₁] at h₅
      nlinarith
    · have h₆ := lt_abs_slotPos hjk (x := linePos n q) (by rw [h₁, abs_zero]; norm_num)
      nlinarith [slotRoot_le (X := slotPos n j (rayPos q)) (η := q.2 / holeRadius n) hε,
        sq_abs (slotPos n j (linePos n q))]
  · rw [h.linePos_eq] at h₁
    rcases h with h | h
    · have := h k
      rw [h₁, abs_zero] at this
      linarith
    · linarith

/-- **Near the highest point of the page the lines are straight.** -/
theorem line_of_round (κ : ℝ) {l y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (h : l * (1 - y) ≤ 2 * y - 1) :
    linePos n (l, y) = l * (1 - y) ∧ lineSpread κ n (l, y) = 1 - y ∧ 1 ≤ lineGap n (l, y) ∧
      discFun n ⟨l * (1 - y), y⟩ = (l * (1 - y)) ^ 2 + y ^ 2 - 1 := by
  have hr := rayPos_of_round hy hy' h
  have h₁ : IsStraight n (l, y) := by
    refine (le_or_gt y (1 / 200)).imp_left fun h₁ k => ?_
    have h₂ := abs_le.1 (abs_holeCentre_sub_le k)
    rw [hr, slotPos, abs_div, abs_of_pos (holeRadius_pos n), lt_div_iff₀ (holeRadius_pos n)]
    exact lt_abs.2 (Or.inr (by linarith [holeRadius_le n]))
  have h₂ := h₁.linePos_eq.trans hr
  have h₃ : 3 / 20 ≤ ‖(⟨l * (1 - y), y⟩ : ℂ) - 4 / 5‖ := by
    rcases le_or_gt (3 / 20) y with h₃ | h₃
    · refine (h₃.trans (le_abs_self y)).trans (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
      simp
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, show ((4 / 5 : ℂ)).re = 4 / 5 by norm_num]
      exact le_abs.2 (Or.inr (by linarith))
  refine ⟨h₂, ?_, h₁.one_le_lineGap, ?_⟩
  · rw [lineSpread, h₂, discScale_of_far h₃, h₁.lineDrop_eq]
    simp
  · rw [discFun_of_far h₃, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring

end FurtherProofs.KuperbergHennings

end
