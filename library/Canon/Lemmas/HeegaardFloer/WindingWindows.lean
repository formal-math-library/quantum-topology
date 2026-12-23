/-
The winding of a function which in separated windows is close to given functions.
-/
import Canon.Lemmas.FloerAnalysis.IND.Winding

/-!
# Winding over windows

Let the zeros of a function on the closed disc lie in finitely many separated windows, and let
it be in each window a unit times a small change of a function whose zeros lie there.  The ratio
of the function by the product of the others extends over the disc without zeros, so the
windings add.

## Main results

* `HeegaardFloer.ModelDisk.hasWinding_sum_of_windows`: the winding is the sum.
-/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate

namespace HeegaardFloer.ModelDisk

/-- **Windings add over windows.**  The windows are where the functions `b i` are at most zero. -/
theorem hasWinding_sum_of_windows {m : ℕ} {F : ℂ → ℂ} {f s δ : Fin m → ℂ → ℂ}
    {b : Fin m → ℂ → ℝ} {μ : Fin m → ℝ} {d : Fin m → ℤ}
    (hF : ContinuousOn F (closedBall 0 1)) (hb : ∀ i, ContinuousOn (b i) (closedBall 0 1))
    (hf : ∀ i, ContinuousOn (f i) (closedBall 0 1))
    (hs : ∀ i, ContinuousOn (s i) {z ∈ closedBall 0 1 | b i z ≤ 0})
    (hδ : ∀ i, ContinuousOn (δ i) {z ∈ closedBall 0 1 | b i z ≤ 0})
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ closedBall (0 : ℂ) 1, b i z ≤ 0 → 0 < b j z)
    (hout : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ i, 0 ≤ b i z) → F z ≠ 0)
    (hfout : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ b i z → f i z ≠ 0) (hμ : ∀ i, 0 < μ i)
    (hbd : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, b i z ≤ 0 → b i z = 0 ∨ ‖z‖ = 1 → μ i ≤ ‖f i z‖)
    (hwin : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, b i z ≤ 0 →
      s i z ≠ 0 ∧ ‖δ i z‖ < μ i ∧ F z = s i z * (f i z + δ i z))
    (hd : ∀ i, HasWinding (f i) (d i)) : HasWinding F (∑ i, d i) := by
  classical
  -- the extension of the quotient over a window
  set ψ : Fin m → ℂ → ℂ := fun i z => 1 + δ i z * conj (f i z) /
    ((max (‖f i z‖ ^ 2) (μ i ^ 2) : ℝ) : ℂ) with hψ
  have hψ0 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, b i z ≤ 0 → ψ i z ≠ 0 := fun i z hz hbz h0 => by
    have hδi := (hwin i z hz hbz).2.1
    have hpos : 0 < max (‖f i z‖ ^ 2) (μ i ^ 2) :=
      lt_max_of_lt_right (pow_pos (hμ i) 2)
    have h1 : ‖δ i z * conj (f i z) / ((max (‖f i z‖ ^ 2) (μ i ^ 2) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_div, norm_mul, norm_real, RCLike.norm_conj, Real.norm_eq_abs, abs_of_pos hpos,
        div_lt_one hpos]
      rcases eq_or_lt_of_le (norm_nonneg (f i z)) with h | h
      · rw [← h, mul_zero]
        exact lt_max_of_lt_right (pow_pos (hμ i) 2)
      · refine (mul_lt_mul_of_pos_right hδi h).trans_le ?_
        nlinarith [le_max_left (‖f i z‖ ^ 2) (μ i ^ 2), le_max_right (‖f i z‖ ^ 2) (μ i ^ 2),
          sq_nonneg (‖f i z‖ - μ i)]
    simp only [hψ] at h0
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  have hψeq : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, b i z ≤ 0 → (b i z = 0 ∨ ‖z‖ = 1) →
      s i z * ψ i z / ∏ j ∈ Finset.univ.erase i, f j z = F z / ∏ j, f j z := fun i z hz hbz h => by
    have hle := hbd i z hz hbz h
    have hfi : f i z ≠ 0 := norm_pos_iff.1 ((hμ i).trans_le hle)
    have hψi : ψ i z * f i z = f i z + δ i z := by
      simp only [hψ]
      rw [max_eq_left (pow_le_pow_left₀ (hμ i).le hle 2), add_mul, one_mul, div_mul_eq_mul_div,
        mul_assoc, ← normSq_eq_conj_mul_self, ← normSq_eq_norm_sq,
        mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (normSq_pos.2 hfi).ne')]
    rw [(hwin i z hz hbz).2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hψi]
    field_simp
  -- the quotient on the whole disc
  set R : ℂ → ℂ := fun z => if h : ∃ i, b i z ≤ 0 then
      s h.choose z * ψ h.choose z / ∏ j ∈ Finset.univ.erase h.choose, f j z
    else F z / ∏ j, f j z with hR
  set K : Option (Fin m) → Set ℂ := fun o => o.elim
    {z ∈ closedBall 0 1 | ∀ i, 0 ≤ b i z} fun i => {z ∈ closedBall 0 1 | b i z ≤ 0}
  have hmain : EqOn R (fun z => F z / ∏ j, f j z) (K none) := fun z hz => by
    simp only [hR]
    split_ifs with h
    · exact hψeq _ z hz.1 h.choose_spec (.inl (le_antisymm h.choose_spec (hz.2 _)))
    · rfl
  have hside : ∀ i, EqOn R (fun z => s i z * ψ i z / ∏ j ∈ Finset.univ.erase i, f j z)
      (K (some i)) := fun i z hz => by
    have h : ∃ i, b i z ≤ 0 := ⟨i, hz.2⟩
    have hi : h.choose = i := by_contra fun hne =>
      absurd h.choose_spec (hdisj i _ (Ne.symm hne) z hz.1 hz.2).not_ge
    simp only [hR, dif_pos h, hi]
  have hne : ∀ i, ∀ z ∈ K (some i), ∏ j ∈ Finset.univ.erase i, f j z ≠ 0 := fun i z hz =>
    Finset.prod_ne_zero_iff.2 fun j hj =>
      hfout j z hz.1 (hdisj i j (Finset.ne_of_mem_erase hj).symm z hz.1 hz.2).le
  have hne' : ∀ z ∈ K none, ∏ j, f j z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun j _ => hfout j z hz.1 (hz.2 j)
  have hcl : ∀ o, IsClosed (K o) := fun o => by
    cases o with
    | none =>
      show IsClosed {z ∈ closedBall (0 : ℂ) 1 | ∀ i, 0 ≤ b i z}
      have h : {z ∈ closedBall (0 : ℂ) 1 | ∀ i, 0 ≤ b i z} =
          closedBall 0 1 ∩ ⋂ i, closedBall 0 1 ∩ b i ⁻¹' Ici 0 := by
        ext z
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
        exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
      rw [h]
      exact isClosed_closedBall.inter (isClosed_iInter fun i =>
        (hb i).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
    | some i => exact (hb i).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hcov : closedBall (0 : ℂ) 1 ⊆ ⋃ o, K o := fun z hz => by
    by_cases h : ∀ i, 0 ≤ b i z
    · exact mem_iUnion.2 ⟨none, hz, h⟩
    · simp only [not_forall, not_le] at h
      obtain ⟨i, hi⟩ := h
      exact mem_iUnion.2 ⟨some i, hz, hi.le⟩
  have hRc : ContinuousOn R (closedBall 0 1) := by
    refine ((locallyFinite_of_finite K).continuousOn_iUnion hcl fun o => ?_).mono hcov
    cases o with
    | none =>
      exact ((hF.mono fun z hz => hz.1).div (continuousOn_finsetProd _ fun j _ =>
        (hf j).mono fun z hz => hz.1) hne').congr hmain
    | some i =>
      refine (((hs i).mul (continuousOn_const.add (((hδ i).mul (continuous_conj.comp_continuousOn
        ((hf i).mono fun z hz => hz.1))).div ?_ fun z _ => ?_))).div
          (continuousOn_finsetProd _ fun j _ => (hf j).mono fun z hz => hz.1) (hne i)).congr
        (hside i)
      · exact continuous_ofReal.comp_continuousOn ((continuous_id.max continuous_const)
          |>.comp_continuousOn (((hf i).mono fun z (hz : z ∈ K (some i)) => hz.1).norm.pow 2))
      · exact ofReal_ne_zero.2 (lt_max_of_lt_right (pow_pos (hμ i) 2)).ne'
  have hR0 : ∀ z ∈ closedBall (0 : ℂ) 1, R z ≠ 0 := fun z hz => by
    obtain ⟨o, ho⟩ := mem_iUnion.1 (hcov hz)
    cases o with
    | none => rw [hmain ho]; exact div_ne_zero (hout z hz ho.2) (hne' z ho)
    | some i =>
      rw [hside i ho]
      exact div_ne_zero (mul_ne_zero (hwin i z hz ho.2).1 (hψ0 i z hz ho.2)) (hne i z ho)
  refine FloerAnalysis.Index.hasWinding_congr_unit
    (FloerAnalysis.Index.hasWinding_prod Finset.univ fun i _ => hd i) hRc hR0 fun z hz => ?_
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hR' : R z = F z / ∏ j, f j z := by
    by_cases h : ∃ i, b i z ≤ 0
    · simp only [hR, dif_pos h]
      exact hψeq _ z hzb h.choose_spec (.inr hz)
    · simp only [hR, dif_neg h]
  rw [hR', div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => (hd j).ne_zero hz)]

end HeegaardFloer.ModelDisk
