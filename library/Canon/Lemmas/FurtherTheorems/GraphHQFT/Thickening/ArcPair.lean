/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponPair

/-!
# Two thickenings of an arc

Two thick boxes with the same middle line, the same ends and the same direction of the framing
differ near the line by a map of space that carries the line to itself, at any speed.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_arcGerm`: the map.
-/

open Set Filter Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

theorem mid_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : mid t ∈ box :=
  ⟨by norm_num [mid], ht, by simp [mid]⟩

theorem layer_subset_within (F : Set Bool) : layer ⊆ within F :=
  fun _ hp => ⟨fun _ => hp.1, fun _ => hp.2⟩

theorem continuous_mid : Continuous mid := by
  unfold mid
  fun_prop

/-- **Two thickenings of an arc** differ by a map of space. -/
theorem exists_arcGerm {F : Set Bool} {A B : ℝ × ℝ × ℝ → W.W} (hA : IsThick W F A)
    (hB : IsThick W F B) (hAB : A '' midline = B '' midline)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid t') →
      (∀ b, t = level b ↔ t' = level b) ∧
        SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => B (1 / 2, t', z))) :
    ∃ (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ), (∀ t ∈ Icc (0 : ℝ) 1, φ (mid t) = mid (τ t)) ∧
      StrictMonoOn τ (Icc 0 1) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ L, ∃ c > 0, ∃ l > 0, HasStrictDerivWithinAt φ L layer (mid t) ∧
        0 < (L (1, 0, 0)).1 ∧ L (0, 1, 0) = (0, c, 0) ∧ L (0, 0, 1) = (0, 0, l)) ∧
      ∀ᶠ p in 𝓝ˢ midline, p ∈ within F → φ p ∈ within F ∧ B (φ p) = A p := by
  have hK : midline ⊆ box := by
    rintro _ ⟨t, ht, rfl⟩
    exact mid_mem_box ht
  obtain ⟨φ, hφb, hφB, hφd⟩ := exists_germ hA hB hK (hAB.subset.trans (image_mono hK))
  have hiB := hB.injOn_box
  have hiA := hA.injOn_box
  have hφB' : ∀ t ∈ Icc (0 : ℝ) 1, B (φ (mid t)) = A (mid t) := fun t ht =>
    (hφB.self_of_nhdsSet _ (mem_image_of_mem mid ht) (layer_subset_within F ht)).2
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, φ (mid t) = mid t' := fun t ht => by
    have hx' := mem_image_of_mem mid ht
    obtain ⟨_, ⟨t', ht', rfl⟩, hyx⟩ := hAB.subset (mem_image_of_mem A hx')
    exact ⟨t', ht', hiB (hφb hx') (mid_mem_box ht') ((hφB' t ht).trans hyx.symm)⟩
  choose! τ hτm hτ using hφ
  have hBτ : ∀ t ∈ Icc (0 : ℝ) 1, A (mid t) = B (mid (τ t)) := fun t ht => by
    rw [← hτ t ht, hφB' t ht]
  have hinj : Injective mid := fun s t h => congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hfr' := fun t ht => hfr t ht _ (hτm t ht) (hBτ t ht)
  have h01 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hτ₀ : τ 0 = 0 := by simpa [level] using ((hfr' 0 h01.1).1 false).1 (by simp [level])
  have hτ₁ : τ 1 = 1 := by simpa [level] using ((hfr' 1 h01.2).1 true).1 (by simp [level])
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictDerivWithinAt φ L layer (mid t) ∧ 0 < L.det ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l) := by
    intro t ht
    obtain ⟨L, hL, hdet, hl⟩ := hφd (mid t) (mem_image_of_mem mid ht)
    refine ⟨L, hL.mono (layer_subset_within F), hdet, hl rfl (by rw [hτ t ht]; rfl) ?_⟩
    rw [hτ t ht]
    exact (hfr' t ht).2
  -- the speed along the line
  have hmid : ∀ t, HasStrictDerivWithinAt mid (ContinuousLinearMap.toSpanSingleton ℝ (0, 1, 0))
      (Icc 0 1) t := fun t => by
    refine (hasStrictDerivWithinAt_affine (ContinuousLinearMap.toSpanSingleton ℝ (0, 1, 0))
      (mid 0)).congr (Eventually.of_forall fun q => ?_)
    simp [mid]
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ L, HasStrictDerivWithinAt φ L layer (mid t) →
      ∀ i, HasStrictDerivWithinAt (fun t => coord i (φ (mid t)) + 0) ((coord i).comp
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (0, 1, 0)))) (Icc 0 1) t := by
    intro t ht L hL i
    exact (hasStrictDerivWithinAt_affine (coord i) 0 (D := univ)).comp (hL.comp (hmid t) ht (by
      filter_upwards [self_mem_nhdsWithin] with q hq using hq)) ht
        (Eventually.of_forall fun _ => mem_univ _)
  have hτe : ∀ t ∈ Icc (0 : ℝ) 1, τ t = coord 1 (φ (mid t)) + 0 := fun t ht => by
    rw [hτ t ht, add_zero]
    rfl
  have hτc : ContinuousOn τ (Icc 0 1) := fun t ht => by
    obtain ⟨L, hL, -⟩ := hL t ht
    exact ((hφm t ht L hL 1).continuousWithinAt ht).congr hτe (hτe t ht)
  have hτs : StrictMonoOn τ (Icc 0 1) := by
    refine hτc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hτ₀, hτ₁]; exact zero_le_one)
      fun s hs t ht h => hinj (hiA (mid_mem_box hs) (mid_mem_box ht) ?_)
    rw [hBτ s hs, hBτ t ht, h]
  refine ⟨φ, τ, hτ, hτs, hτ₀, hτ₁, fun t ht => ?_, hφB⟩
  obtain ⟨L, hL, hdet, l, hl, hz⟩ := hL t ht
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc_zero_one t ht
  have hconst : ∀ i, i ≠ 1 → coord i (L (0, 1, 0)) = 0 := by
    intro i hi
    have h := (hφm t ht L hL i).hasFDerivWithinAt ht
    have h' : HasFDerivWithinAt (fun t => coord i (φ (mid t)) + 0) (0 : ℝ →L[ℝ] ℝ) (Icc 0 1) t := by
      refine (hasFDerivWithinAt_const (coord i (mid 0)) t (Icc 0 1)).congr (fun s hs => ?_) ?_
      · rw [hτ s hs]
        fin_cases i <;> simp [mid] at hi ⊢
      · rw [hτ t ht]
        fin_cases i <;> simp [mid] at hi ⊢
    simpa using DFunLike.congr_fun (hu.eq h h') (1 : ℝ)
  have hc : L (0, 1, 0) = (0, (L (0, 1, 0)).2.1, 0) :=
    Prod.ext (hconst 0 (by simp)) (Prod.ext rfl (hconst 2 (by simp)))
  have hc₀ : 0 ≤ (L (0, 1, 0)).2.1 := by
    have h := ((hφm t ht L hL 1).hasFDerivWithinAt ht).hasDerivWithinAt
    have h' : HasDerivWithinAt τ _ (Icc 0 1) t := h.congr hτe (hτe t ht)
    have h'' := hτs.monotoneOn.derivWithin_nonneg (x := t)
    rw [h'.derivWithin hu] at h''
    simpa using h''
  rw [det_of_sheet hz, hc] at hdet
  simp only [mul_zero, sub_zero] at hdet
  have h₁ := pos_of_mul_pos_left hdet hl.le
  have h₂ : 0 < (L (1, 0, 0)).1 := pos_of_mul_pos_left h₁ hc₀
  exact ⟨L, _, pos_of_mul_pos_right h₁ h₂.le, l, hl, hL, h₂, hc, hz⟩

end FurtherTheorems.GraphHQFT.Thickening

end
