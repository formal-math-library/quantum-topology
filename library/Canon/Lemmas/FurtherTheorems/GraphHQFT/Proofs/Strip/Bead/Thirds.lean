/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Strips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Stretch

/-!
# The strip of a half of an arc with an inserted coupon

A coupon is inserted in a half of an arc.  Then its strip is divided in three: from the middle of
the first piece to the coupon, from there to the middle of the second piece, and from there to the
old end.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_thirds`: the coordinates on the strip.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_stripMap`: those on all strips.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')
  (hm : Γ'.arc (J.piece true) (1 / 2, 1 / 2, 0) = Γ.arc J.whole (1 / 2, 1 / 2, 0))

include hm

/-- The strips that end in the new coupon are in the upper half of the strip of the arc. -/
theorem exists_upper (e : Bool) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    ∃ t ∈ Icc (0 : ℝ) 1, strip (J.piece e, e) p = strip (J.whole, true) (t, p.2) := by
  obtain ⟨h, hc, hs, hM, H, hl⟩ := J.exists_height (J.piece true)
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [J.arc_piece] at H
  have h₀ : h 0 = 0 := by simpa [level] using hl false fun h => by simpa using J.piece_injective h
  have h₁ : h (1 / 2) = 1 / 2 := height_injective (hM hmid.1) hmid.1 hmid.2
    ((H _ hmid.1 0 hmid.2).symm.trans hm)
  -- the lower half is that of the first piece
  suffices K : ∃ y ∈ Icc (0 : ℝ) 1, strip (J.piece e, e) p = Γ.arc J.whole (1 / 2, y, p.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t < 1 / 2 →
        Γ'.arc (J.piece true) (1 / 2, t, p.2) ≠ Γ.arc J.whole (1 / 2, y, p.2) by
    obtain ⟨y, hy, e₁, K⟩ := K
    have hy' : 1 / 2 ≤ y := by
      by_contra! hy'
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hc.mono (Icc_subset_Icc_right (by norm_num))) ⟨h₀.trans_le hy.1, hy'.le.trans h₁.ge⟩
      have ht' : t < 1 / 2 := lt_of_le_of_ne ht.2 (by rintro rfl; exact hy'.ne h₁)
      exact K t ⟨ht.1, by linarith⟩ ht' (H t ⟨ht.1, by linarith⟩ _ hp.2)
    obtain ⟨s, hs, e₂⟩ := exists_block_eq_armBlock ((J.whole, true), true) (s := 2 * y - 1)
      ⟨by linarith, by linarith [hy.2]⟩
    refine ⟨s, hs, e₁.trans ?_⟩
    rw [strip, e₂, armBlock]
    congr 2
    · norm_num
    · norm_num [AffineMap.lineMap_apply, level]
      ring
  rcases le_total p.1 (1 / 2) with hs' | hs'
  · have e₁ := block_zero_arm (J.inner e) true hs' p.2
    rw [J.tip_inner] at e₁
    have ht := (convex_Icc (0 : ℝ) 1).lineMap_mem hmid.1 (level_mem e) (t := 2 * p.1)
      ⟨by linarith [hp.1.1], by linarith⟩
    obtain ⟨y, hy, e₂⟩ := J.exists_arc_mid (J.piece e) ht hp.2
    rw [J.arc_piece] at e₂
    refine ⟨y, hy, e₁.trans e₂, fun t ht' hlt h => ?_⟩
    have h := h.trans e₂.symm
    cases e
    · exact (Γ'.arc_disjoint _ _ fun h => by simpa using J.piece_injective h).ne_of_mem
        (mem_image_of_mem _ (middle_mem_box ht' hp.2))
          (mem_image_of_mem _ (middle_mem_box ht hp.2)) h
    · have := height_injective ht' ht hp.2 h
      norm_num [AffineMap.lineMap_apply, level] at this
      linarith [hp.1.1]
  · have e₁ := J.block_inner e true ⟨hs', hp.1.2⟩ hp.2
    have ht := (convex_Icc (0 : ℝ) 1).lineMap_mem hmid.1 (level_mem (J.below.2 != e))
      (t := 2 - 2 * p.1) ⟨by linarith [hp.1.2], by linarith⟩
    obtain ⟨y, hy, e₂⟩ := J.inserted _ ht _ hp.2
    refine ⟨y, hy, e₁.trans e₂, fun t ht' hlt h => ?_⟩
    obtain ⟨e', top, hm', he'⟩ := Γ'.arc_coupon _ _ _ (middle_mem_box ht' hp.2) _
      (middle_mem_box ht hp.2) (h.trans e₂.symm)
    obtain ⟨i, hi⟩ := List.get_of_mem hm'
    rcases J.leg_cases ⟨J.coupon none, top, i⟩ with ⟨l, hl⟩ | ⟨e'', hl⟩
    · simpa using J.coupon.injective (congrArg Sigma.fst hl)
    · have h₂ := (J.tip_inner e'').symm.trans ((congrArg Leg.tip hl).trans hi)
      obtain rfl := J.piece_injective (congrArg Prod.fst h₂)
      obtain rfl : true = e' := congrArg Prod.snd h₂
      have he' : t = 1 := he'
      linarith

/-- **The strip of the half of an arc with the inserted coupon is divided in three.** -/
theorem exists_thirds : ∃ b : ℝ × ℝ → ℝ, ContinuousOn b stripBox ∧
    (∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => b (s, ζ)) (Icc 0 1)) ∧
    (∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, b (level e, ζ) = level e) ∧
    (∀ e, ∀ p ∈ stripBox, strip (J.piece e, e) p =
      strip (J.whole, true) (b ((bif e then p.1 else 2 - p.1) / 3, p.2), p.2)) ∧
    ∀ p ∈ stripBox, strip (J.piece false, true) p =
      strip (J.whole, true) (b ((2 + p.1) / 3, p.2), p.2) := by
  choose τ hτ hH using fun e => exists_along (J.whole, true)
    (continuousOn_strip ((J.piece e, e), true)) fun p hp => J.exists_upper hm e hp
  obtain ⟨g, hc, hg, h₀, h₁, -, hg'⟩ := J.exists_stretch hm (J.whole, true)
  have hg' : ∀ p ∈ stripBox, strip (J.piece false, true) p = strip (J.whole, true) (g p.1, p.2) :=
    fun p hp => by
      have := hg' true p hp
      rwa [J.half_whole] at this
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  -- the ends of the thirds
  have h₂ : ∀ ζ ∈ Icc (-1 : ℝ) 1, τ true (0, ζ) = 0 := fun ζ hζ => by
    obtain ⟨g', -, -, -, -, h₀', h⟩ := J.exists_stretch hm (J.whole, false)
    have h : strip (J.piece true, false) (0, ζ) = strip (J.whole, false) (0, ζ) := by
      have h := h true (0, ζ) ⟨hz.1, hζ⟩
      rwa [J.half_whole, h₀' (by simp)] at h
    obtain ⟨h₃, h₄⟩ := hH true (0, ζ) ⟨hz.1, hζ⟩
    refine eq_of_strip_eq h₃ hz.1 hζ (h₄.symm.trans ((strip_zero (J.piece true, true) ζ).trans ?_))
    rw [strip_zero, strip_zero] at h
    rw [strip_zero]
    exact h
  have h₃ : ∀ ζ ∈ Icc (-1 : ℝ) 1, τ true (1, ζ) = τ false (1, ζ) := fun ζ hζ => by
    obtain ⟨h₃, h₄⟩ := hH true (1, ζ) ⟨hz.2, hζ⟩
    obtain ⟨h₅, h₆⟩ := hH false (1, ζ) ⟨hz.2, hζ⟩
    refine eq_of_strip_eq h₃ h₅ hζ (h₄.symm.trans (Eq.trans ?_ h₆))
    rw [J.block_inner _ _ (by norm_num) hζ, J.block_inner _ _ (by norm_num) hζ]
    norm_num
  have h₄ : ∀ ζ ∈ Icc (-1 : ℝ) 1, τ false (0, ζ) = g 0 := fun ζ hζ => by
    obtain ⟨h₃, h₄⟩ := hH false (0, ζ) ⟨hz.1, hζ⟩
    exact eq_of_strip_eq h₃ ⟨h₀, h₁ ▸ hg.monotoneOn hz.1 hz.2 zero_le_one⟩ hζ
      (h₄.symm.trans (((strip_zero (J.piece false, false) ζ).trans
        (strip_zero (J.piece false, true) ζ).symm).trans (hg' (0, ζ) ⟨hz.1, hζ⟩)))
  -- the thirds are stretched
  have hcont : ∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun s => τ e (s, ζ)) (Icc 0 1) :=
    fun e ζ hζ => (hτ e).comp (by fun_prop) fun s hs => ⟨hs, hζ⟩
  have hinj : ∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, InjOn (fun s => τ e (s, ζ)) (Icc 0 1) :=
    fun e ζ hζ s hs t ht h => eq_of_strip_eq (h := (J.piece e, e)) hs ht hζ
      ((hH e (s, ζ) ⟨hs, hζ⟩).2.trans ((congrArg (fun u => strip (J.whole, true) (u, ζ)) h).trans
        (hH e (t, ζ) ⟨ht, hζ⟩).2.symm))
  have ht : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => τ true (s, ζ)) (Icc 0 1) := fun ζ hζ =>
    (hcont true ζ hζ).strictMonoOn_of_injOn_Icc zero_le_one
      ((h₂ ζ hζ).trans_le (hH true (1, ζ) ⟨hz.2, hζ⟩).1.1) (hinj true ζ hζ)
  have hf : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictAntiOn (fun s => τ false (s, ζ)) (Icc 0 1) := fun ζ hζ => by
    refine (hcont false ζ hζ).strictAntiOn_of_injOn_Icc zero_le_one ?_ (hinj false ζ hζ)
    by_contra! h
    obtain ⟨h₅, h₆⟩ := hH false (0, ζ) ⟨hz.1, hζ⟩
    obtain ⟨s, hs, h₇⟩ := intermediate_value_Icc zero_le_one (hcont true ζ hζ)
      ⟨(h₂ ζ hζ).trans_le h₅.1, h.le.trans (h₃ ζ hζ).ge⟩
    have h₈ := (hH true (s, ζ) ⟨hs, hζ⟩).2.trans ((congrArg
      (fun u => strip (J.whole, true) (u, ζ)) h₇).trans h₆.symm)
    -- the pieces do not meet in their middles
    obtain rfl : s = 0 := by
      rcases strip_eq_cases (p := (s, ζ)) (q := (0, ζ)) ⟨hs, hζ⟩ ⟨hz.1, hζ⟩ h₈ with
        ⟨h, -⟩ | ⟨e, h, h'⟩
      · simp at h
      · cases e
        exacts [h, (zero_ne_one h').elim]
    exact (Γ'.arc_disjoint _ _ fun h => by simpa using J.piece_injective h).ne_of_mem
      (mem_image_of_mem _ (middle_mem_box (by norm_num) hζ))
      (mem_image_of_mem _ (middle_mem_box (by norm_num) hζ)) ((strip_zero (J.piece true, true)
        ζ).symm.trans (h₈.trans (strip_zero (J.piece false, false) ζ)))
  obtain ⟨b, hb, hs, H⟩ := exists_join (hτ true) (hτ false) (f₃ := fun p => g p.1)
    (hc.comp continuousOn_fst fun p hp => hp.1) ht hf (fun _ _ => hg) h₃ h₄
  refine ⟨b, hb, hs, fun e ζ hζ => ?_, fun e p hp => ?_, fun p hp => ?_⟩
  · cases e
    · have h := (H (0, ζ) ⟨hz.1, hζ⟩).1
      rw [h₂ ζ hζ] at h
      simpa [level] using h
    · have h := (H (1, ζ) ⟨hz.2, hζ⟩).2.2
      norm_num [h₁] at h
      simpa [level] using h
  · refine (hH e p hp).2.trans ?_
    cases e
    exacts [congrArg (fun u => strip _ (u, p.2)) (H p hp).2.1.symm,
      congrArg (fun u => strip _ (u, p.2)) (H p hp).1.symm]
  · rw [(H p hp).2.2]
    exact hg' p hp

/-- **The strips of the new graph in coordinates of the old strips.** -/
theorem exists_stripMap : ∃ B : Γ.StripMap, (∀ h, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map h (1, ζ) = (1, ζ)) ∧
    (∀ a ≠ (J.whole, true), ∀ p ∈ stripBox, strip (J.half a) p = strip a (B.map a p)) ∧
    (∀ e, ∀ p ∈ stripBox, strip (J.piece e, e) p =
      strip (J.whole, true) (B.map (J.whole, true) ((bif e then p.1 else 2 - p.1) / 3, p.2))) ∧
    ∀ p ∈ stripBox, strip (J.piece false, true) p =
      strip (J.whole, true) (B.map (J.whole, true) ((2 + p.1) / 3, p.2)) := by
  obtain ⟨b, hb, hs, he, h₁, h₂⟩ := J.exists_thirds hm
  have H : ∀ a, ∃ b' : ℝ × ℝ → ℝ, ContinuousOn b' stripBox ∧
      (∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => b' (s, ζ)) (Icc 0 1)) ∧
      (∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, b' (level e, ζ) = level e) ∧
      (a = (J.whole, true) → b' = b) ∧
      (a ≠ (J.whole, true) → ∀ p ∈ stripBox, strip (J.half a) p = strip a (b' p, p.2)) := by
    intro a
    by_cases ha : a = (J.whole, true)
    · exact ⟨b, hb, hs, he, fun _ => rfl, fun h => (h ha).elim⟩
    · obtain ⟨g, hc, hg, -, h₁, h₀, h⟩ := J.exists_stretch hm a
      refine ⟨fun p => g p.1, hc.comp continuousOn_fst fun p hp => hp.1, fun _ _ => hg,
        fun e ζ hζ => ?_, fun h => (ha h).elim, fun _ => h true⟩
      cases e
      exacts [h₀ ha, h₁]
  choose f hf hs he h₃ h₄ using H
  refine ⟨.ofStretch f hf hs he, fun h ζ hζ => Prod.ext (he h true ζ hζ) rfl, h₄, ?_⟩
  simp only [StripMap.ofStretch, h₃ _ rfl]
  exact ⟨h₁, h₂⟩

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion

end
