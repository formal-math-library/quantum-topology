/-
Foams with the same seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Basic
import Canon.Lemmas.PlaneTangle.Sides
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Foams with the same seams

Two smooth functions with the same simple zeros have the same signs, if they have the same sign at
one point. So two left-directed foams with the same seams and dots are joined by the straight line
between their gaps, and this is an isotopy.

## Main results

* `FoamCat.SpaceFoam.mul_nonneg_of_zeros`: functions with the same simple zeros.
* `FoamCat.SpaceFoam.IsLeftDirected.exists_isIsotopy_of_gap_eq_zero_iff`: foams with the same seams
  and dots are isotopic.
* `FoamCat.SpaceFoam.IsIsotopy.exists_trans`: isotopies are composed.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

/-! ### Functions with the same simple zeros -/

section Zeros

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {z : E}

/-- Two functions which vanish together, in the first order, have the same signs or opposite signs
near each common zero. -/
theorem eventually_mul_nonneg_or (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, f z = 0 ↔ g z = 0) (hz : f z = 0) (hf' : fderiv ℝ f z ≠ 0) (hg' : fderiv ℝ g z ≠ 0) :
    (∀ᶠ w in 𝓝 z, 0 ≤ f w * g w) ∨ ∀ᶠ w in 𝓝 z, f w * g w ≤ 0 := by
  have hh : ∀ w ∉ {w | f w = 0}, ∀ᶠ w' in 𝓝 w, (0 < f w') = (0 < f w) := fun w hw => by
    rcases lt_or_gt_of_ne hw with h1 | h1
    · filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds h1)] with w' h2
      exact propext (iff_of_false h2.not_gt h1.not_gt)
    · filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds h1)] with w' h2
      exact propext (iff_of_true h2 h1)
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ g z v := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hg'
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 h1⟩
    · exact ⟨v, h1⟩
  obtain ⟨P, hP⟩ := PlaneTangle.exists_side hh hg ((h z).1 hz) hv (.of_forall h)
  obtain ⟨Q, hQ⟩ := PlaneTangle.exists_side hh hg.neg (by rw [(h z).1 hz, neg_zero])
    (v := -v) (by rwa [fderiv_fun_neg, neg_apply, map_neg, neg_neg])
    (.of_forall fun w => (h w).trans neg_eq_zero.symm)
  have key : ∀ᶠ w in 𝓝 z, (0 ≤ g w → (P → 0 ≤ f w) ∧ (¬P → f w ≤ 0)) ∧
      (g w ≤ 0 → (Q → 0 ≤ f w) ∧ (¬Q → f w ≤ 0)) := by
    filter_upwards [hP, hQ] with w h1 h2
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rcases h3.eq_or_lt with h3 | h3
      · simp [(h w).2 h3.symm]
      · exact h1 h3 ▸ ⟨le_of_lt, le_of_not_gt⟩
    · rcases h3.eq_or_lt with h3 | h3
      · simp [(h w).2 h3]
      · exact h2 (neg_pos.2 h3) ▸ ⟨le_of_lt, le_of_not_gt⟩
  by_cases hP' : P <;> by_cases hQ' : Q
  · refine absurd (IsLocalMin.fderiv_eq_zero (key.mono fun w h1 => ?_)) hf'
    rw [hz]
    exact (le_total 0 (g w)).elim (fun h => (h1.1 h).1 hP') fun h => (h1.2 h).1 hQ'
  · exact .inl (key.mono fun w h1 => (le_total 0 (g w)).elim
      (fun h => mul_nonneg ((h1.1 h).1 hP') h)
      fun h => mul_nonneg_of_nonpos_of_nonpos ((h1.2 h).2 hQ') h)
  · exact .inr (key.mono fun w h1 => (le_total 0 (g w)).elim
      (fun h => mul_nonpos_of_nonpos_of_nonneg ((h1.1 h).2 hP') h)
      fun h => mul_nonpos_of_nonneg_of_nonpos ((h1.2 h).1 hQ') h)
  · refine absurd (IsLocalMax.fderiv_eq_zero (key.mono fun w h1 => ?_)) hf'
    rw [hz]
    exact (le_total 0 (g w)).elim (fun h => (h1.1 h).2 hP') fun h => (h1.2 h).2 hQ'

/-- Two functions with the same simple zeros have everywhere the same signs if they have the same
sign at one point. -/
theorem mul_nonneg_of_zeros (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ z, f z = 0 ↔ g z = 0)
    (hf' : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0) (hg' : ∀ z, g z = 0 → fderiv ℝ g z ≠ 0) {z₀ : E}
    (h₀ : 0 < f z₀ * g z₀) (z : E) : 0 ≤ f z * g z := by
  have hfg : Continuous fun w => f w * g w := hf.continuous.mul hg.continuous
  have hor : ∀ z, (∀ᶠ w in 𝓝 z, 0 ≤ f w * g w) ∨ ∀ᶠ w in 𝓝 z, f w * g w ≤ 0 := fun z => by
    by_cases hz : f z = 0
    · exact eventually_mul_nonneg_or hf hg h hz (hf' z hz) (hg' z ((h z).1 hz))
    · rcases (mul_ne_zero hz (mt (h z).2 hz)).lt_or_gt with h1 | h1
      · exact .inr ((hfg.continuousAt.eventually (gt_mem_nhds h1)).mono fun w hw => le_of_lt hw)
      · exact .inl ((hfg.continuousAt.eventually (lt_mem_nhds h1)).mono fun w hw => le_of_lt hw)
  refine ((hor z).resolve_right fun hz => ?_).self_of_nhds
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_univ _ _
    (isOpen_setOfPred_eventually_nhds (p := fun w => 0 ≤ f w * g w))
    (isOpen_setOfPred_eventually_nhds (p := fun w => f w * g w ≤ 0)) (fun z _ => hor z)
    ⟨z₀, mem_univ _, (hfg.continuousAt.eventually (lt_mem_nhds h₀)).mono fun w hw => le_of_lt hw⟩
    ⟨z, mem_univ _, hz⟩
  have h1 : f =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hw, hw'] with u hu hu'
    exact (mul_eq_zero.1 (hu'.antisymm hu)).elim id (h u).2
  exact hf' w h1.self_of_nhds (by rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply])

end Zeros

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F G : SpaceFoam ι}

/-! ### Foams with the same seams -/

/-- A foam is left-directed if its gaps have the signs of those of a left-directed foam, and
proportional derivatives on the seams. -/
theorem IsLeftDirected.congr (hF : F.IsLeftDirected κ N) (hs : ∀ k, ContDiff ℝ ∞ (G.gap k))
    (ho : ∀ k, k = 0 ∨ N ≤ k → ∀ z, G.gap k z = 1) (hd : G.dot = F.dot)
    (h0 : ∀ k z, G.gap k z = 0 ↔ F.gap k z = 0) (h1 : ∀ k z, 0 < G.gap k z ↔ 0 < F.gap k z)
    (h2 : ∀ k z, F.gap k z = 0 → ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ (G.gap k) z = a • fderiv ℝ (F.gap k) z) :
    G.IsLeftDirected κ N where
  smooth := hs
  outer := ho
  side k z hz := mt (h0 k z).1 (hF.side k z hz)
  ends t ht := (hF.ends t ht).imp fun w ⟨⟨xs, hl, hx, h3⟩, h4, h5⟩ =>
    ⟨⟨xs, hl, hx, fun x k => by rw [h0, h3]⟩, fun x hx k hk => by
      obtain ⟨a, ha, h6⟩ := h2 k _ ((h0 k _).1 hk)
      rw [dx, h6]
      exact mul_ne_zero ha (h4 x hx k ((h0 k _).1 hk)), by rwa [hd]⟩
  seam k z hk := by
    obtain ⟨a, ha, h6⟩ := h2 k _ ((h0 k _).1 hk)
    rw [h6]
    exact smul_ne_zero ha (hF.seam k z ((h0 k _).1 hk))
  vertex k l z hkl hk hl := by
    obtain ⟨a, ha, h6⟩ := h2 k _ ((h0 k _).1 hk)
    obtain ⟨b, hb, h7⟩ := h2 l _ ((h0 l _).1 hl)
    refine (hF.vertex k l z hkl ((h0 k _).1 hk) ((h0 l _).1 hl)).imp (fun ⟨m, h3, h4, h5⟩ =>
      ⟨m, h3, h4, (h1 m z).2 h5⟩) fun h3 h4 => h3 (mul_left_cancel₀ (mul_ne_zero ha hb) ?_)
    simp only [dx, dt, h6, h7, smul_apply, smul_eq_mul] at h4 ⊢
    linarith
  corner k l m z hkl hlm hk hl hm := (hF.corner k l m z hkl hlm ((h0 k _).1 hk) ((h0 l _).1 hl)
    ((h0 m _).1 hm)).imp fun i hi => ⟨hi.1, hi.2.1, (h1 i z).2 hi.2.2⟩
  dot i b a j hi := by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := hF.dot i b a j hi
    rw [hd]
    exact ⟨h3, h4, h5, h6, (h1 _ _).2 h7, (h1 _ _).2 h8, fun k hk hk' => by
      have h10 := h9 k hk hk'
      exact (lt_or_gt_of_ne (mt (h0 k _).1 h10.ne)).resolve_right (mt (h1 k _).1 h10.not_gt)⟩

/-- **Foams with the same seams and dots are isotopic**, by the straight line between their gaps. -/
theorem IsLeftDirected.exists_isIsotopy_of_gap_eq_zero_iff (hF : F.IsLeftDirected κ N)
    (hG : G.IsLeftDirected κ N) (h0 : ∀ k z, F.gap k z = 0 ↔ G.gap k z = 0) (hd : F.dot = G.dot)
    (h1 : ∀ k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → F.gap k z = G.gap k z) :
    ∃ H, IsIsotopy κ N H ∧ H 0 = F ∧ H 1 = G := by
  have hsign : ∀ k z, 0 ≤ F.gap k z * G.gap k z := fun k =>
    mul_nonneg_of_zeros (hF.smooth k) (hG.smooth k) (h0 k) (hF.seam k) (hG.seam k) (z₀ := 1) (by
      rw [← h1 k 1 (.inl (by simp))]
      exact mul_self_pos.2 (hF.side k 1 (by simp)))
  let χ : ℝ → ℝ := Real.smoothTransition
  have hχ0 : ∀ s, 0 ≤ χ s := Real.smoothTransition.nonneg
  have hχ1 : ∀ s, 0 ≤ 1 - χ s := fun s => sub_nonneg.2 (Real.smoothTransition.le_one s)
  -- the signs on the way
  have key : ∀ s k z, F.gap k z ≠ 0 →
      0 < F.gap k z * ((1 - χ s) * F.gap k z + χ s * G.gap k z) := fun s k z hz => by
    have h2 := mul_self_pos.2 hz
    have h3 := (hsign k z).lt_of_ne (mul_ne_zero hz (mt (h0 k z).2 hz)).symm
    rcases (hχ0 s).eq_or_lt with h4 | h4
    · rwa [← h4, sub_zero, one_mul, zero_mul, add_zero]
    · nlinarith [mul_pos h4 h3, mul_nonneg (hχ1 s) h2.le]
  have h2 : ∀ k z, F.gap k z = 0 → G.gap k z = 0 := fun k z => (h0 k z).1
  refine ⟨fun s => ⟨fun k z => (1 - χ s) * F.gap k z + χ s * G.gap k z, F.dot⟩,
    ⟨fun s => hF.congr (fun k => ?_) (fun k hk z => ?_) rfl (fun k z => ?_) (fun k z => ?_)
      fun k z hz => ?_, fun k => ?_, fun i => contDiff_const, fun s k z hz => ?_⟩, ?_, ?_⟩
  · exact (contDiff_const.mul (hF.smooth k)).add (contDiff_const.mul (hG.smooth k))
  · simp [hF.outer k hk, hG.outer k hk]
  · refine ⟨fun h3 => by_contra fun h4 => ?_, fun h3 => by simp [h3, h2 k z h3]⟩
    have h5 := key s k z h4
    simp only at h3
    rw [h3, mul_zero] at h5
    exact h5.false
  · by_cases hz : F.gap k z = 0
    · simp [hz, h2 k z hz]
    · exact ⟨fun h3 => pos_of_mul_pos_left (key s k z hz) h3.le, fun h3 =>
        pos_of_mul_pos_right (key s k z hz) h3.le⟩
  · obtain ⟨a, ha, h3⟩ := PlaneTangle.exists_fderiv_eq_smul
      ((hF.smooth k).differentiable (by simp) z) ((hG.smooth k).differentiable (by simp) z) hz
      (h2 k z hz) (hF.seam k z hz) (hG.seam k z (h2 k z hz)) (.of_forall fun w h3 =>
        (nonneg_of_mul_nonneg_right (hsign k w) h3).lt_of_ne' (mt (h0 k w).2 h3.ne'))
    refine ⟨(1 - χ s) + χ s * a, ?_, ?_⟩
    · rcases (hχ0 s).eq_or_lt with h4 | h4
      · rw [← h4, sub_zero, zero_mul, add_zero]
        exact one_ne_zero
      · exact (add_pos_of_nonneg_of_pos (hχ1 s) (mul_pos h4 ha)).ne'
    · rw [fderiv_fun_add (((hF.smooth k).differentiable (by simp) z).const_mul _)
        (((hG.smooth k).differentiable (by simp) z).const_mul _),
        fderiv_const_mul ((hF.smooth k).differentiable (by simp) z),
        fderiv_const_mul ((hG.smooth k).differentiable (by simp) z), h3, add_smul, mul_smul]
  · have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ => χ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h3).mul ((hF.smooth k).comp contDiff_snd)).add
      (h3.mul ((hG.smooth k).comp contDiff_snd))
  · simp only [h1 k z hz]
    ring
  · simp [χ]
  · simp [χ, hd]

/-! ### Isotopies -/

/-- Isotopies can be composed. -/
theorem IsIsotopy.exists_trans {H K : ℝ → SpaceFoam ι} (hH : IsIsotopy κ N H)
    (hK : IsIsotopy κ N K) (h : H 1 = K 0) :
    ∃ L, IsIsotopy κ N L ∧ L 0 = H 0 ∧ L 1 = K 1 := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  let χ' : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hχ' : ContDiff ℝ ∞ χ' :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  -- one of the two isotopies stands still
  let L : ℝ → SpaceFoam ι := fun s =>
    ⟨fun k z => (H (χ s)).gap k z + (K (χ' s)).gap k z - (H 1).gap k z,
      fun i => (H (χ s)).dot i + (K (χ' s)).dot i - (H 1).dot i⟩
  have hL : ∀ s, s ≤ 1 / 2 → L s = H (χ s) := fun s hs => by
    have h1 : χ' s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [L, h1, h]
  have hL' : ∀ s, 1 / 2 ≤ s → L s = K (χ' s) := fun s hs => by
    have h1 : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [L, h1]
  refine ⟨L, ⟨fun s => ?_, fun k => ?_, fun i => ?_, fun s k z hz => ?_⟩, ?_, ?_⟩
  · rcases le_total s (1 / 2) with hs | hs
    · rw [hL s hs]
      exact hH.isLeftDirected _
    · rw [hL' s hs]
      exact hK.isLeftDirected _
  · exact (((hH.gap k).comp ((hχ.comp contDiff_fst).prodMk contDiff_snd)).add
      ((hK.gap k).comp ((hχ'.comp contDiff_fst).prodMk contDiff_snd))).sub
      (((hH.isLeftDirected 1).smooth k).comp contDiff_snd)
  · exact (((hH.dot i).comp hχ).add ((hK.dot i).comp hχ')).sub contDiff_const
  · simp only [L, hH.fixed _ k z hz, hK.fixed _ k z hz]
  · rw [hL 0 (by norm_num)]
    simp [χ]
  · rw [hL' 1 (by norm_num)]
    norm_num [χ']

end FoamCat.SpaceFoam
