/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.LowerEnd

/-!
# Boxes with two given ends

Two thick boxes run along a box, one from its lower end and one, further up, to its upper end.  Then
the box can be made narrower at its ends, such that it has the ends of the two boxes.

## Main results

* `FurtherTheorems.GraphHQFT.RunsAlong.exists_ends`: the narrower box.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick subBox mapsTo_flip)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F F₀ F₁ : Set Bool} {f g g₀ g₁ k : ℝ × ℝ × ℝ → W.W}
  {h h' h₀ h₁ v v' v₀ v₁ : ℝ → ℝ}

namespace RunsAlong

/-- A box along a box along a third one runs along this. -/
theorem trans (H : RunsAlong f g h v) (H' : RunsAlong g k h' v')
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, v' t ∈ Icc (0 : ℝ) 1) :
    RunsAlong f k (h ∘ h') fun t => v (h' t) * v' t where
  strictMonoOn := H.strictMonoOn.comp H'.strictMonoOn H'.mapsTo
  mapsTo := H.mapsTo.comp H'.mapsTo
  exists_width p hp := by
    obtain ⟨w', hw', e'⟩ := H'.exists_width p hp
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hp
    obtain ⟨h₆, h₇⟩ := hv _ h₃
    obtain ⟨w, hw, e⟩ := H.exists_width (1 / 2 + w' * (p.1 - 1 / 2), h' p.2.1, v' p.2.1 * p.2.2)
      ⟨⟨by nlinarith [hw'.1, hw'.2], by nlinarith [hw'.1, hw'.2]⟩, H'.mapsTo h₃,
        by simp only; nlinarith, by simp only; nlinarith⟩
    refine ⟨w * w', ⟨mul_pos hw.1 hw'.1, mul_le_one₀ hw.2 hw'.1.le hw'.2⟩, ?_⟩
    rw [e', e]
    exact congrArg f (Prod.ext (by ring) (Prod.ext rfl (by simp only; ring)))

/-- Both boxes are turned by a half turn. -/
theorem flip (H : RunsAlong f g h v) : RunsAlong (f ∘ subBox 1 (-1) 1 (-1))
    (g ∘ subBox 1 (-1) 1 (-1)) (fun t => 1 - h (1 - t)) fun t => v (1 - t) := by
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ht t' ht' h => sub_lt_sub_left (H.strictMonoOn (hI ht') (hI ht) (by linarith)) 1,
    fun t ht => hI (H.mapsTo (hI ht)), fun p hp => ?_⟩
  obtain ⟨w, hw, e⟩ := H.exists_width _ (mapsTo_flip hp)
  refine ⟨w, hw, e.trans (congrArg f ?_)⟩
  simp only [subBox]
  refine Prod.ext (by ring) (Prod.ext ?_ ?_)
  · simp only [neg_mul, one_mul, ← sub_eq_add_neg]
    ring
  · simp only [neg_mul, one_mul, ← sub_eq_add_neg]

/-- **The upper end of a box is made that of a box along it.** -/
theorem exists_upperEnd (H : RunsAlong f g h v) (hf : IsThick W F f) (hg : IsThick W F₁ g)
    (hv : ContDiff ℝ ∞ v) (hv' : ∀ t, v t ∈ Ioc (0 : ℝ) 1) (hv₁ : ∀ t ≤ 1 / 2, v t = 1)
    (h₀ : 0 < h 0) (h₁ : h 1 = 1) (hF : true ∈ F ↔ true ∈ F₁) :
    ∃ (f' : ℝ × ℝ × ℝ → W.W) (ρ θ : ℝ → ℝ), IsThick W F f' ∧ RunsAlong f f' ρ v ∧
      StrictMonoOn θ (Icc 0 1) ∧ (∀ y ∈ Icc (0 : ℝ) 1, θ y ∈ Icc (0 : ℝ) 1 ∧ ρ (θ y) = y) ∧
      RunsAlong f' g (θ ∘ h) 1 ∧ (∀ p, 7 / 8 < p.2.1 → f' p = g p) ∧
      (∃ b > 0, ∀ p, p.2.1 ≤ b → f' p = f p) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, y ≤ h (1 / 2) → ∀ s z, f' (s, θ y, z) = f (s, y, z) := by
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hτ : ∀ p, subBox 1 (-1) 1 (-1) (subBox 1 (-1) 1 (-1) p) = p := fun p => by
    simp only [subBox]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  have hτ' : ∀ f : ℝ × ℝ × ℝ → W.W, (f ∘ subBox 1 (-1) 1 (-1)) ∘ subBox 1 (-1) 1 (-1) = f :=
    fun f => funext fun p => congrArg f (hτ p)
  obtain ⟨f', ρ, θ, hf', hρ, -, hθ, hρθ, hg', hl, ⟨b, hb, hu⟩, hm⟩ := H.flip.exists_lowerEnd
    (hf.flip (F' := {e | (!e) ∈ F}) fun _ => Iff.rfl)
    (hg.flip (F' := {e | (!e) ∈ F₁}) fun _ => Iff.rfl) (hv.comp (by fun_prop)) (fun t => hv' _)
    (fun t ht => hv₁ _ (by linarith)) (by simp [h₁]) (by simpa using h₀) hF
  refine ⟨f' ∘ subBox 1 (-1) 1 (-1), fun t => 1 - ρ (1 - t), fun y => 1 - θ (1 - y),
    hf'.flip (fun e => by simp), ?_, fun y hy y' hy' h => sub_lt_sub_left
      (hθ (hI hy') (hI hy) (by linarith)) 1, fun y hy => ⟨hI (hρθ _ (hI hy)).1, by
        simp only [sub_sub_cancel, (hρθ _ (hI hy)).2]⟩, ?_, fun p hp => ?_,
    ⟨1 - b, by linarith, fun p hp => ?_⟩, fun y hy hy' s z => ?_⟩
  · have := hρ.flip
    simpa only [hτ', sub_sub_cancel] using this
  · have := hg'.flip
    rw [hτ'] at this
    convert this using 1
    · funext t
      simp
    · rfl
  · exact (hl _ (by simp only [subBox]; linarith)).trans (congrArg g (hτ p))
  · exact (hu _ (by simp only [subBox]; linarith)).trans (congrArg f (hτ p))
  · have := hm (1 - y) (hI hy) (by norm_num; linarith) (1 - s) z
    simp only [Function.comp_apply, subBox] at this ⊢
    convert this using 3 <;> ring_nf

/-- **The ends of a box are made those of two boxes along it.**  The new box runs along the old one,
at the heights `ρ` and with the depths `v`, and the two boxes run along it with full depth.  Its
middle is that of the lower box, and the part between the two boxes stays, at the heights `θ`. -/
theorem exists_ends (H₀ : RunsAlong f g₀ h₀ v₀) (H₁ : RunsAlong f g₁ h₁ v₁) (hf : IsThick W F f)
    (hg₀ : IsThick W F₀ g₀) (hg₁ : IsThick W F₁ g₁) (hv₀ : ContDiff ℝ ∞ v₀) (hv₁ : ContDiff ℝ ∞ v₁)
    (hv₀' : ∀ t, v₀ t ∈ Ioc (0 : ℝ) 1) (hv₁' : ∀ t, v₁ t ∈ Ioc (0 : ℝ) 1)
    (hv₀₁ : ∀ t ≥ 1 / 2, v₀ t = 1) (hv₁₀ : ∀ t ≤ 1 / 2, v₁ t = 1) (h₀₀ : h₀ 0 = 0) (h₁₁ : h₁ 1 = 1)
    (h₀₁ : h₀ 1 ≤ h₁ 0) (hF₀ : false ∈ F ↔ false ∈ F₀) (hF₁ : true ∈ F ↔ true ∈ F₁) :
    ∃ (f' : ℝ × ℝ × ℝ → W.W) (ρ v θ : ℝ → ℝ), IsThick W F f' ∧ RunsAlong f f' ρ v ∧
      (∀ t, v t ∈ Ioc (0 : ℝ) 1) ∧ SurjOn ρ (Icc 0 1) (Icc 0 1) ∧ RunsAlong f' g₀ (θ ∘ h₀) 1 ∧
      RunsAlong f' g₁ (θ ∘ h₁) 1 ∧
      (∃ b > 0, ∀ p, (p.2.1 < b → f' p = g₀ p) ∧ (1 - b < p.2.1 → f' p = g₁ p)) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, g₀ (1 / 2, 1 / 2, z) = f' (1 / 2, 1 / 2, z)) ∧
      ∀ y ∈ Icc (h₀ 1) (h₁ 0), θ y ∈ Icc (0 : ℝ) 1 ∧ ∀ s z, f' (s, θ y, z) = f (s, y, z) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have hl : 0 < h₀ 1 := h₀₀ ▸ H₀.strictMonoOn h01.1 h01.2.1 one_pos
  have hu : h₁ 0 < 1 := h₁₁ ▸ H₁.strictMonoOn h01.1 h01.2.1 one_pos
  have hm := H₁.strictMonoOn.monotoneOn h01.1 h01.2.2 (by norm_num)
  obtain ⟨f', ρ, θ, hf', hρ, hθ, hρθ, hg', hu', ⟨b, hb, hl'⟩, hm'⟩ :=
    H₁.exists_upperEnd hf hg₁ hv₁ hv₁' hv₁₀ (hl.trans_le h₀₁) h₁₁ hF₁
  have hθ₀ : θ 0 = 0 := by
    refine le_antisymm ?_ (hρθ 0 h01.1).1.1
    by_contra h
    have := hρ.strictMonoOn h01.1 (hρθ 0 h01.1).1 (not_le.1 h)
    rw [(hρθ 0 h01.1).2] at this
    exact this.not_ge (hρ.mapsTo h01.1).1
  have hh₀ : ∀ t ∈ Icc (0 : ℝ) 1, h₀ t ≤ h₁ (1 / 2) := fun t ht =>
    ((H₀.strictMonoOn.monotoneOn ht h01.2.1 ht.2).trans h₀₁).trans hm
  have H₀' : RunsAlong f' g₀ (θ ∘ h₀) v₀ := by
    refine ⟨hθ.comp H₀.strictMonoOn H₀.mapsTo, fun t ht => (hρθ _ (H₀.mapsTo ht)).1, fun p hp => ?_⟩
    obtain ⟨w, hw, e⟩ := H₀.exists_width p hp
    exact ⟨w, hw, e.trans (hm' _ (H₀.mapsTo hp.2.1) (hh₀ _ hp.2.1) _ _).symm⟩
  have hθ₁ : θ (h₀ 1) < 1 := (hθ (H₀.mapsTo h01.2.1) h01.2.1 (h₀₁.trans_lt hu)).trans_le
    (hρθ 1 h01.2.1).1.2
  obtain ⟨f'', ρ', θ', hf'', hρ', hρh, hθ', hρθ', hg'', hl'', ⟨b', hb', hu''⟩, hm''⟩ :=
    H₀'.exists_lowerEnd hf' hg₀ hv₀ hv₀' hv₀₁ (by simp [h₀₀, hθ₀]) hθ₁ hF₀
  have hle : ∀ y ∈ Icc (h₀ 1) 1, y ∈ Icc (0 : ℝ) 1 ∧ θ (h₀ (1 / 2)) ≤ θ y := fun y hy => by
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hl.le.trans hy.1, hy.2⟩
    exact ⟨hy', hθ.monotoneOn (H₀.mapsTo h01.2.2) hy'
      ((H₀.strictMonoOn.monotoneOn h01.2.2 h01.2.1 (by norm_num)).trans hy.1)⟩
  refine ⟨f'', ρ ∘ ρ', _, θ' ∘ θ, hf'', hρ.trans hρ' fun t _ => Ioc_subset_Icc_self (hv₀' t),
    fun t => ⟨mul_pos (hv₁' _).1 (hv₀' _).1, mul_le_one₀ (hv₁' _).2 (hv₀' _).1.le (hv₀' _).2⟩,
    fun y hy => ⟨θ' (θ y), (hρθ' _ (hρθ y hy).1).1, ?_⟩, hg'', ⟨?_, ?_, fun p hp => ?_⟩,
    ⟨min (1 / 8) (1 - b'), by positivity, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩, fun z hz => ?_,
    fun y hy => ?_⟩
  · rw [Function.comp_apply, (hρθ' _ (hρθ y hy).1).2, (hρθ y hy).2]
  · exact (hθ'.comp hθ fun y hy => (hρθ y hy).1).comp H₁.strictMonoOn H₁.mapsTo
  · exact fun t ht => (hρθ' _ (hρθ _ (H₁.mapsTo ht)).1).1
  · obtain ⟨w, hw, e⟩ := hg'.exists_width p hp
    have h₂ := hle (h₁ p.2.1) ⟨h₀₁.trans (H₁.strictMonoOn.monotoneOn h01.1 hp.2.1 hp.2.1.1),
      (H₁.mapsTo hp.2.1).2⟩
    exact ⟨w, hw, e.trans (hm'' _ (hρθ _ h₂.1).1 h₂.2 _ _).symm⟩
  · exact hl'' p (hp.trans_le (min_le_left _ _))
  · have h₂ := min_le_left (1 / 8) (1 - b')
    have h₃ := min_le_right (1 / 8) (1 - b')
    rw [hu'' p (by linarith), hu' p (by linarith)]
  · have h₂ : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ box := ⟨h01.2.2, h01.2.2, hz⟩
    obtain ⟨w, -, e⟩ := H₀'.exists_width _ h₂
    obtain ⟨w', -, e'⟩ := hρ'.exists_width _ h₂
    rw [e, e', hρh]
    simp
  · have h₂ := hle y ⟨hy.1, hy.2.trans (H₁.mapsTo h01.1).2⟩
    exact ⟨(hρθ' _ (hρθ y h₂.1).1).1, fun s z => (hm'' _ (hρθ _ h₂.1).1 h₂.2 s z).trans
      (hm' y h₂.1 (hy.2.trans hm) s z)⟩

end RunsAlong

end FurtherTheorems.GraphHQFT

end
