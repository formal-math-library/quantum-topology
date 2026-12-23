/-
The lines of the page with holes are smooth before they end.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageBend
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.RayLines
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smoothness of the lines of the page

The lines which fill the page with holes depend smoothly on the label and the height where they have
not ended, except at the lowest points of the holes.

## Main definitions

* `FurtherProofs.KuperbergHennings.slitBase n`: the lowest points of the holes.

## Main results

* `FurtherProofs.KuperbergHennings.isSlotPoint_of_near`: the coordinates beside a hole.
* `FurtherProofs.KuperbergHennings.contDiffAt_linePos`, `contDiffAt_lineSpread`: smoothness.
* `FurtherProofs.KuperbergHennings.fderiv_linePos_pos`: the lines are ordered.
-/

open scoped ContDiff Topology
open Filter Set Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The lowest points of the holes. -/
def slitBase (n : ℕ) : Set Plane :=
  {p | ∃ k : Fin n, p = !₂[holeCentre n k, -holeRadius n]}

theorem slotRoot_le {ε X η : ℝ} (hε : 0 < ε) : slotRoot ε X η ≤ |X| := by
  have h₁ := mul_nonneg (slotCut_nonneg X) (slotWidth_nonneg η)
  have h₂ : 0 ≤ slotCut X * slotSlack ε η :=
    mul_nonneg (slotCut_nonneg X) (mul_nonneg hε.le (ramp_nonneg _))
  have h₃ : √(X ^ 2 - slotCut X * slotWidth η) ≤ |X| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [slotRoot]
  linarith

/-- **The coordinates beside a hole** of a point of a line which has not ended. -/
theorem isSlotPoint_of_near {k : Fin n} {q : ℝ × ℝ} (hq : |slotPos n k (rayPos q)| ≤ 10)
    (hg : 0 ≤ lineGap n q) (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0)
    (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    IsSlotPoint (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) := by
  have hε := holeRadius_pos n
  obtain ⟨h₁, h₂⟩ := discFun_nonpos_iff.1 hf
  refine ⟨by rwa [← lineGap_of_near hq], ?_, ?_, fun ⟨h₃, h₄⟩ => hb ⟨k, ?_⟩⟩
  · have h₃ := norm_expand_sub_eq k (linePos n q) q.2
    rw [slotPos_linePos_of_near hq] at h₃
    have h₄ := slotBend_sq_le (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n)
    nlinarith [h₂ k]
  · rw [mul_div_cancel₀ _ hε.ne']
    exact (abs_le.1 ((Complex.abs_im_le_norm _).trans h₁)).1
  · rw [linePos_of_near hq, slotBend, h₃, mul_zero, mul_zero, add_zero,
      (div_eq_iff hε.ne').1 h₄, neg_one_mul]

theorem continuous_slotPos_rayPos (k : Fin n) :
    Continuous fun q : ℝ × ℝ => slotPos n k (rayPos q) :=
  (contDiff_rayPos.continuous.sub continuous_const).div_const _

theorem contDiff_slotPos_rayPos (k : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => slotPos n k (rayPos q) :=
  (contDiff_rayPos.sub contDiff_const).div_const _

theorem eventually_near {k : Fin n} {q : ℝ × ℝ} (hq : |slotPos n k (rayPos q)| ≤ 9) :
    ∀ᶠ q' in 𝓝 q, |slotPos n k (rayPos q')| ≤ 10 := by
  filter_upwards [(continuous_slotPos_rayPos k).abs.continuousAt.eventually_lt_const
    (show |slotPos n k (rayPos q)| < 10 by linarith)] with q' h using h.le

theorem IsStraight.eventually {q : ℝ × ℝ} (h : IsStraight n q) : ∀ᶠ q' in 𝓝 q, IsStraight n q' := by
  rcases h with h | h
  · have h₁ : ∀ k : Fin n, ∀ᶠ q' in 𝓝 q, 9 < |slotPos n k (rayPos q')| := fun k =>
      (continuous_slotPos_rayPos k).abs.continuousAt.eventually_const_lt (h k)
    filter_upwards [eventually_all.2 h₁] with q' h using Or.inl h
  · filter_upwards [continuousAt_snd.eventually_const_lt h] with q' h using Or.inr h

/-- **The lines are smooth.** -/
theorem contDiffAt_linePos {q : ℝ × ℝ} (hg : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    ContDiffAt ℝ ∞ (linePos n) q := by
  rcases near_or_isStraight n q with ⟨k, hk, -⟩ | h
  · have h₁ := (isSlotPoint_of_near (k := k) (by linarith) hg hf hb).contDiffAt (holeRadius_pos n)
    have h₂ := h₁.comp q ((contDiff_slotPos_rayPos k).contDiffAt.prodMk
      (contDiff_snd.div_const (holeRadius n)).contDiffAt)
    refine ((contDiffAt_const (c := holeCentre n k)).add
      ((contDiffAt_const (c := holeRadius n)).mul h₂)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_near hk] with q' hq' using linePos_of_near hq'
  · refine contDiff_rayPos.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h.eventually] with q' hq' using hq'.linePos_eq

theorem contDiffAt_lineDrop {q : ℝ × ℝ} (hg : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    ContDiffAt ℝ ∞ (lineDrop n) q := by
  rcases near_or_isStraight n q with ⟨k, hk, -⟩ | h
  · have h₁ := (isSlotPoint_of_near (k := k) (by linarith) hg hf hb).contDiffAt_drop
      (holeRadius_pos n)
    have h₂ := h₁.comp q ((contDiff_slotPos_rayPos k).contDiffAt.prodMk
      (contDiff_snd.div_const (holeRadius n)).contDiffAt)
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [eventually_near hk] with q' hq' using lineDrop_of_near hq'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually] with q' hq' using hq'.lineDrop_eq

/-- **The spread is smooth.** -/
theorem contDiffAt_lineSpread (κ : ℝ) {q : ℝ × ℝ} (hg : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    ContDiffAt ℝ ∞ (lineSpread κ n) q := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => discScale ⟨linePos n q, q.2⟩) q :=
    contDiff_discScale.contDiffAt.comp q (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
      ((contDiffAt_linePos hg hf hb).prodMk contDiffAt_snd))
  exact ((h₁.sqrt (discScale_pos _).ne').mul (contDiffAt_const.sub contDiffAt_snd)).mul
    (contDiffAt_const.mul (contDiffAt_lineDrop hg hf hb)).exp

/-- **The lines are ordered** from the left to the right. -/
theorem fderiv_linePos_pos {q : ℝ × ℝ} (h : q.2 < 1) (hg : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    0 < fderiv ℝ (linePos n) q (1, 0) := by
  obtain ⟨d, hd, h₁⟩ := exists_hasDerivAt_rayPos (l := q.1) h
  have h₂ : HasDerivAt (fun l => linePos n (l, q.2)) (fderiv ℝ (linePos n) q (1, 0)) q.1 :=
    ((contDiffAt_linePos hg hf hb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq q.1
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)) rfl
  have hc : ContinuousAt (fun l : ℝ => (l, q.2)) q.1 := by fun_prop
  rcases near_or_isStraight n q with ⟨k, hk, -⟩ | h'
  · have hε := holeRadius_pos n
    obtain ⟨d', hd', h₃⟩ := (isSlotPoint_of_near (k := k) (by linarith) hg hf hb).exists_hasDerivAt hε
    have h₄ : HasDerivAt (fun l => slotPos n k (rayPos (l, q.2))) (d / holeRadius n) q.1 :=
      (h₁.sub_const _).div_const _
    have h₅ : HasDerivAt (fun l => linePos n (l, q.2)) (holeRadius n * (d' * (d / holeRadius n)))
        q.1 := by
      refine (((h₃.comp q.1 h₄).const_mul (holeRadius n)).const_add
        (holeCentre n k)).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually (eventually_near hk)] with l hl using linePos_of_near hl
    rw [h₂.unique h₅]
    positivity
  · rw [h₂.unique (h₁.congr_of_eventuallyEq ?_)]
    · exact hd
    · filter_upwards [hc.eventually h'.eventually] with l hl using hl.linePos_eq

end FurtherProofs.KuperbergHennings

end
