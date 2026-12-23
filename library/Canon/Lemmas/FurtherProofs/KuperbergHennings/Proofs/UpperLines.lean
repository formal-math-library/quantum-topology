/-
The lines of the page with holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineEnd
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineSlit
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineTop
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageLines

/-!
# The lines which fill the page with holes

The page with holes, cut along the slits below the holes, is filled by lines which come down from
its highest point.

## Main results

* `FurtherProofs.KuperbergHennings.nonempty_pageLines`: the lines.
-/

open scoped ContDiff
open Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The rise is smooth. -/
theorem contDiffAt_rise (κ : ℝ) {q : ℝ × ℝ} (h : q.2 < 1) (hg : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n) :
    ContDiffAt ℝ ∞ (fun q => -discFun n ⟨linePos n q, q.2⟩ / lineSpread κ n q ^ 2) q :=
  ((contDiff_discFun n).contDiffAt.comp q (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
    ((contDiffAt_linePos hg hf hb).prodMk contDiffAt_snd))).neg.div
      ((contDiffAt_lineSpread κ hg hf hb).pow 2) (pow_pos (lineSpread_pos κ h) 2).ne'

/-- **The lines fill the page** without the slits. -/
theorem exists_linePos_eq_apply {p : Plane} (hf : discFun n (toPlane.symm p) < 0)
    (hp : p ∉ ⋃ k : Fin n, pageSlit (-1) k) :
    p 1 < 1 ∧ ∃ l, 0 < lineGap n (l, p 1) ∧ linePos n (l, p 1) = p 0 := by
  have h : toPlane.symm p = ⟨p 0, p 1⟩ := by
    rw [← toPlane_symm_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  refine exists_linePos_eq (h ▸ hf) fun k hk => ?_
  by_contra! hy
  exact hp (Set.mem_iUnion.2 ⟨k, hk, by simpa using hy, hf.le⟩)

/-- The lowest points of the holes are on the boundary of the page. -/
theorem discFun_eq_zero_of_mem_slitBase {p : Plane} (hp : p ∈ slitBase n) :
    discFun n (toPlane.symm p) = 0 := by
  obtain ⟨k, rfl⟩ := hp
  rw [toPlane_symm_apply]
  have h := holeRadius_pos n
  refine le_antisymm (discFun_line_nonpos_iff.2 ?_) (not_lt.1 fun h₁ => ?_)
  · rw [abs_neg, abs_of_pos h]
    exact ⟨le_rfl, by linarith [holeRadius_le n, half_lt_slitEnd k]⟩
  · have h₂ := (discFun_line_neg_iff.1 h₁).1
    rw [abs_neg, abs_of_pos h] at h₂
    exact lt_irrefl _ h₂

/-- **The lines which fill the page** with holes, cut along the slits below the holes. -/
theorem nonempty_pageLines (n : ℕ) : Nonempty (PageLines (fun p => discFun n (toPlane.symm p))
    (⋃ k : Fin n, pageSlit (-1) k) (slitBase n)
    {p | 0 < p 1 ∧ ∃ k : Fin n, ‖expand n (toPlane.symm p) - k.val‖ ^ 2 < 3 / 800}) := by
  obtain ⟨κ, -, hκ⟩ := exists_hole_bound
  refine ⟨⟨linePos n, lineSpread (κ + 1) n, lineGap n, contDiff_lineGap,
    fun q h => lineSpread_pos _ h, fun q _ h => continuousAt_linePos h,
    fun q _ h => continuousAt_lineSpread _ h, ?_, ?_, ?_, ?_, fun q _ _ h => fderiv_lineGap_pos h,
    ?_, ?_, fun p => exists_linePos_eq_apply, ?_, ?_, fun p => discFun_eq_zero_of_mem_slitBase,
    ?_, ?_, ?_⟩⟩ <;> simp only [toPlane_symm_apply]
  · exact fun q _ h₁ h₂ h₃ => contDiffAt_linePos h₁ h₂ h₃
  · exact fun q _ h₁ h₂ h₃ => contDiffAt_lineSpread _ h₁ h₂ h₃
  · exact fun q h h₁ h₂ h₃ => fderiv_linePos_pos h h₁ h₂ h₃
  · intro q h h₁ h₂ h₃
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_rise hκ (l := q.1) h h₁ h₂ h₃
    have h₄ := ((contDiffAt_rise (κ + 1) h h₁ h₂ h₃).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)) rfl
    rwa [h₄.unique hd']
  · exact fun l y y' h h' h₁ h₂ => ⟨(lineGap_pos_of_lt h h₁ h₂).1, rise_lt_rise hκ h h' h₁ h₂⟩
  · exact fun l l' y h h₁ h₂ h₃ e => eq_of_linePos_eq h h₁ h₂ h₃ e
  · intro q h h₁ h₂ h₃
    obtain ⟨k, hk, hk', -⟩ := Set.mem_iUnion.1 h₃
    have h₄ : 0 ≤ q.2 := nonneg_of_lineGap_pos h₁ h₂ hk
    have h₅ : (0 : ℝ) < -q.2 := by simpa using hk'
    linarith
  · intro q h h₁ h₂
    obtain ⟨k, hk, hk'⟩ := exists_of_lineGap_eq_zero h₁ h₂
    exact Set.mem_iUnion.2 ⟨k, hk, by simpa using hk', by rwa [toPlane_symm_apply]⟩
  · rintro _ ⟨k, rfl⟩
    have hρ := holeRadius_pos n
    have hc : ∀ i : Fin 2, Continuous fun z : Plane => z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    filter_upwards [(hc 1).continuousAt.eventually_lt_const
        (show (!₂[holeCentre n k, -holeRadius n] : Plane) 1 < 0 from neg_neg_of_pos hρ),
      (((hc 0).sub continuous_const).div_const (holeRadius n)).abs.continuousAt.eventually_lt_const
        (show |((!₂[holeCentre n k, -holeRadius n] : Plane) 0 - holeCentre n k) / holeRadius n| < 9
          by simp)]
    rintro _ hy hk q rfl hg hf hb
    exact mul_fderiv_linePos_nonneg hg (toPlane_symm_apply _ _ ▸ hf) hb hy hk
  · exact fun l y h h₁ h₂ => line_of_round _ h h₁ h₂
  · rintro q - h₁ h₂ ⟨h₃, k, hk⟩
    rw [toPlane_symm_apply] at hk
    exact fderiv_discFun_linePos_nonpos h₁ h₂ h₃ hk

end FurtherProofs.KuperbergHennings

end
