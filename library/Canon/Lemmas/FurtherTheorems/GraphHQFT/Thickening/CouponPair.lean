/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Edges
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Germ

/-!
# Two thickenings of a coupon

Two thick boxes with the same coupon, the same bases and the same direction of the framing differ
near the coupon by a map of space as in `exists_couponIsotopy`.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_couponGerm`: the map.
-/

open Set Filter Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The determinant of a linear map that keeps the plane of the unit square and the line along the
framing. -/
theorem det_of_sheet {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {l : ℝ} (hz : L (0, 0, 1) = (0, 0, l)) :
    L.det = ((L (1, 0, 0)).1 * (L (0, 1, 0)).2.1 - (L (1, 0, 0)).2.1 * (L (0, 1, 0)).1) * l := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord),
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord, hz]
  ring

theorem sheet_mem_box {x : ℝ × ℝ} (hx : x ∈ unitSquare) : sheet x ∈ box :=
  ⟨hx.1, hx.2, by simp⟩

variable {W : HQFT.Cobordism.{0} 2}

/-- **Two thickenings of a coupon** differ by a map of space. -/
theorem exists_couponGerm {A B : ℝ × ℝ × ℝ → W.W} (hA : IsThick W ∅ A) (hB : IsThick W ∅ B)
    (hAB : A '' (sheet '' unitSquare) = B '' (sheet '' unitSquare))
    (hfr : ∀ x ∈ unitSquare, ∀ y ∈ unitSquare, A (sheet x) = B (sheet y) →
      (∀ b, x.2 = level b ↔ y.2 = level b) ∧
        SameRay ℝ (speed fun z => A (x.1, x.2, z)) (speed fun z => B (y.1, y.2, z))) :
    ∃ (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (α : ℝ × ℝ → ℝ × ℝ), BijOn α unitSquare unitSquare ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e) ∧
      (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (α (level e, t)).1 = level e) ∧
      (∀ x ∈ unitSquare, φ (sheet x) = sheet (α x)) ∧
      (∀ x ∈ unitSquare, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
        HasStrictDerivWithinAt φ L univ (sheet x) ∧ Injective L ∧
          ∃ l > 0, L (0, 0, 1) = (0, 0, l)) ∧
      ∀ᶠ p in 𝓝ˢ (sheet '' unitSquare), B (φ p) = A p := by
  have hK : sheet '' unitSquare ⊆ box := by
    rintro _ ⟨x, hx, rfl⟩
    exact sheet_mem_box hx
  have hw : within ∅ = univ := by simp [within]
  obtain ⟨φ, hφb, hφB, hφd⟩ := exists_germ hA hB hK
    (hAB.subset.trans (image_mono hK))
  rw [hw] at hφB hφd
  replace hφB : ∀ᶠ p in 𝓝ˢ (sheet '' unitSquare), B (φ p) = A p := hφB.mono fun p hp =>
    (hp (mem_univ _)).2
  have hiB := hB.injOn_box
  have hiA := hA.injOn_box
  have hφ : ∀ x ∈ unitSquare, ∃ y ∈ unitSquare, φ (sheet x) = sheet y := fun x hx => by
    have hx' := mem_image_of_mem sheet hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hAB.subset (mem_image_of_mem A hx')
    exact ⟨y, hy, hiB (hφb hx') (sheet_mem_box hy) ((hφB.self_of_nhdsSet _ hx').trans hyx.symm)⟩
  choose! α hαm hα using hφ
  have hBα : ∀ x ∈ unitSquare, A (sheet x) = B (sheet (α x)) := fun x hx => by
    rw [← hα x hx, hφB.self_of_nhdsSet _ (mem_image_of_mem sheet hx)]
  have hinj : Injective sheet := fun x y h => congrArg shadow h
  have hb : BijOn α unitSquare unitSquare := by
    refine ⟨hαm, fun x hx y hy h => hinj (hiA (sheet_mem_box hx) (sheet_mem_box hy) ?_),
      fun y hy => ?_⟩
    · rw [hBα x hx, hBα y hy, h]
    · obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ := hAB.superset (mem_image_of_mem B (mem_image_of_mem sheet hy))
      exact ⟨x, hx, hinj (hiB (sheet_mem_box (hαm x hx)) (sheet_mem_box hy)
        ((hBα x hx).symm.trans hyx))⟩
  have hh : ∀ x ∈ unitSquare, ∀ e, x.2 = level e ↔ (α x).2 = level e := fun x hx =>
    (hfr x hx _ (hαm x hx) (hBα x hx)).1
  have hL : ∀ x ∈ unitSquare, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictDerivWithinAt φ L univ (sheet x) ∧ 0 < L.det ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l) := by
    intro x hx
    obtain ⟨L, hL, hdet, hl⟩ := hφd (sheet x) (mem_image_of_mem sheet hx)
    refine ⟨L, hL, hdet, hl rfl (by rw [hα x hx]; rfl) ?_⟩
    rw [hα x hx]
    exact (hfr x hx _ (hαm x hx) (hBα x hx)).2
  have hL' : ∀ x ∈ unitSquare, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictDerivWithinAt φ L univ (sheet x) ∧ Injective L ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l) :=
    fun x hx => by
      obtain ⟨L, hL, hdet, hl⟩ := hL x hx
      exact ⟨L, hL, (LinearMap.equivOfDetNeZero _ hdet.ne').injective, hl⟩
  refine ⟨φ, α, hb, fun e s hs => (hh _ ⟨hs, by cases e <;> simp [level]⟩ e).1 rfl,
    fun e t ht => ?_,
    hα, hL', hφB⟩
  obtain ⟨hαd, -⟩ := exists_straight hb hα hL'
  have hm : ((1 / 2, 0) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
  obtain ⟨L, hL, hdet, l, hl, hz⟩ := hL _ hm
  have h₁ : HasStrictDerivWithinAt sheet sheet unitSquare (1 / 2, 0) :=
    (hasStrictDerivWithinAt_affine sheet 0).congr (Eventually.of_forall fun q => by simp)
  have h₂ := hL.comp h₁ hm (Eventually.of_forall fun _ => mem_univ _)
  have h₃ := (hasStrictDerivWithinAt_affine shadow 0 (D := univ)).comp h₂ hm
    (Eventually.of_forall fun _ => mem_univ _)
  refine fst_edge hb hαd hh (A := shadow.comp (L.comp sheet)) (h₃.congr ?_) ?_ e ht
  · filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hα q hq]
    simp
  · rw [det_of_sheet hz] at hdet
    exact pos_of_mul_pos_left hdet hl.le

end FurtherTheorems.GraphHQFT.Thickening

end
