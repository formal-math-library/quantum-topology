/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-!
# Shears of the plane

Two increasing maps of the line which are the identity off the unit interval act on the horizontal
lines through the bottom and the top of the unit square; a shear of the plane extends them.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.hat`: the piecewise linear bump of radius `η`.
* `FurtherTheorems.GraphHQFT.Thickening.shear`: the shear, at the time `u`.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.isHomeomorph_of_forall_notMem`: bijections that move only
  points of a compact set are homeomorphisms.
* `FurtherTheorems.GraphHQFT.Thickening.isHomeomorph_shear`: shears are homeomorphisms.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- A continuous bijection that moves only points of a compact set is a homeomorphism. -/
theorem isHomeomorph_of_forall_notMem {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) (hb : Bijective f) {C : Set X} (hC : IsCompact C) (h : ∀ x ∉ C, f x = x) :
    IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, fun Z hZ => ?_, hb⟩
  have e : f '' Z = f '' (C ∩ Z) ∪ closure Cᶜ ∩ Z := by
    have hcl : ∀ x ∈ closure Cᶜ, f x = x := fun x hx =>
      closure_minimal (s := Cᶜ) (t := {x | f x = x}) (fun y hy => h y hy)
        (isClosed_eq hf continuous_id) hx
    refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_right) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨x, ⟨hxC, hx⟩, rfl⟩
      · exact Or.inr (by rw [h x hxC]; exact ⟨subset_closure hxC, hx⟩)
    · rintro x ⟨hx, hxZ⟩
      exact ⟨x, hxZ, hcl x hx⟩
  rw [e]
  exact ((hC.inter_right hZ).image hf).isClosed.union (isClosed_closure.inter hZ)

/-- The piecewise linear bump of radius `η`. -/
def hat (η r : ℝ) : ℝ :=
  max 0 (1 - |r| / η)

theorem hat_nonneg (η r : ℝ) : 0 ≤ hat η r :=
  le_max_left _ _

theorem hat_le_one {η : ℝ} (hη : 0 < η) (r : ℝ) : hat η r ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ |r| / η := by positivity
                         linarith)

theorem hat_zero (η : ℝ) : hat η 0 = 1 := by
  simp [hat]

theorem hat_of_le {η r : ℝ} (hη : 0 < η) (h : η ≤ |r|) : hat η r = 0 :=
  max_eq_left (by have := (one_le_div hη).2 h
                  linarith)

theorem continuous_hat (η : ℝ) : Continuous (hat η) := by
  unfold hat
  fun_prop

theorem abs_hat_sub_le {η : ℝ} (hη : 0 < η) (r s : ℝ) : |hat η r - hat η s| ≤ η⁻¹ * |r - s| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hη, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub r s

theorem hat_add_hat_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (r : ℝ) :
    hat η r + hat η (r - 1) ≤ 1 := by
  rcases le_total r (1 / 2) with h | h
  · rw [hat_of_le hη (r := r - 1) (by rw [abs_of_nonpos (by linarith)]; linarith), add_zero]
    exact hat_le_one hη r
  · rw [hat_of_le hη (r := r) (by rw [abs_of_nonneg (by linarith)]; linarith), zero_add]
    exact hat_le_one hη _

/-- The shear of the plane which is, at the time `1`, the map `h₀` on the line through the bottom of
the unit square and `h₁` on that through the top. -/
def shear (η : ℝ) (h₀ h₁ : ℝ → ℝ) (u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + u * (hat η x.2 * (h₀ x.1 - x.1) + hat η (x.2 - 1) * (h₁ x.1 - x.1)), x.2)

variable {η : ℝ} {h₀ h₁ : ℝ → ℝ}

theorem continuous_shear (η : ℝ) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) :
    Continuous fun p : ℝ × ℝ × ℝ => shear η h₀ h₁ p.1 p.2 := by
  have := continuous_hat η
  unfold shear
  fun_prop

theorem shear_of_fixed {u : ℝ} {x : ℝ × ℝ} (h : h₀ x.1 = x.1) (h' : h₁ x.1 = x.1) :
    shear η h₀ h₁ u x = x := by
  simp [shear, h, h']

theorem strictMono_shear (hη : 0 < η) (hη' : η ≤ 1 / 2) (hm₀ : StrictMono h₀) (hm₁ : StrictMono h₁)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : StrictMono fun s => (shear η h₀ h₁ u (s, t)).1 := by
  intro s s' hs
  have h := hat_add_hat_le hη hη' t
  have ha := hat_nonneg η t
  have hb := hat_nonneg η (t - 1)
  have h₁' := hm₀ hs
  have h₂' := hm₁ hs
  simp only [shear]
  set a := u * hat η t with ha'
  set b := u * hat η (t - 1) with hb'
  have ha₀ : 0 ≤ a := mul_nonneg hu.1 ha
  have hb₀ : 0 ≤ b := mul_nonneg hu.1 hb
  have hab : a + b ≤ 1 := by
    rw [ha', hb', ← mul_add]
    exact mul_le_one₀ hu.2 (add_nonneg ha hb) h
  have key : 0 < (1 - (a + b)) * (s' - s) + a * (h₀ s' - h₀ s) + b * (h₁ s' - h₁ s) := by
    rcases hab.lt_or_eq with hlt | heq
    · have := mul_pos (sub_pos.2 hlt) (sub_pos.2 hs)
      nlinarith [mul_nonneg ha₀ (sub_pos.2 h₁').le, mul_nonneg hb₀ (sub_pos.2 h₂').le]
    · rcases ha₀.lt_or_eq with ha₁ | ha₁
      · nlinarith [mul_pos ha₁ (sub_pos.2 h₁'), mul_nonneg hb₀ (sub_pos.2 h₂').le]
      · have hb₁ : b = 1 := by linarith
        rw [← ha₁, hb₁]
        linarith
  linarith [mul_add u (hat η t * (h₀ s - s)) (hat η (t - 1) * (h₁ s - s)),
    mul_add u (hat η t * (h₀ s' - s')) (hat η (t - 1) * (h₁ s' - s')),
    mul_assoc u (hat η t) (h₀ s - s), mul_assoc u (hat η t) (h₀ s' - s'),
    mul_assoc u (hat η (t - 1)) (h₁ s - s), mul_assoc u (hat η (t - 1)) (h₁ s' - s')]

theorem bijective_shear (hη : 0 < η) (hη' : η ≤ 1 / 2) (hm₀ : StrictMono h₀) (hm₁ : StrictMono h₁)
    (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Bijective (shear η h₀ h₁ u) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · have h₂ : x.2 = y.2 := (Prod.ext_iff.1 h).2
    refine Prod.ext ((strictMono_shear hη hη' hm₀ hm₁ hu x.2).injective ?_) h₂
    have e : (x.1, x.2) = x := rfl
    have e' : (y.1, x.2) = y := Prod.ext rfl h₂
    simp only [e, e', h]
  · have hc : Continuous fun s => (shear η h₀ h₁ u (s, x.2)).1 :=
      continuous_fst.comp ((continuous_shear η hc₀ hc₁).comp
        (f := fun s => (u, s, x.2)) (by fun_prop))
    have hid : ∀ s ∉ Ioo (0 : ℝ) 1, (shear η h₀ h₁ u (s, x.2)).1 = s := fun s hs => by
      rw [shear_of_fixed (hi₀ s hs) (hi₁ s hs)]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := min x.1 0) (b := max x.1 1)
      ((min_le_right _ _).trans (zero_le_one.trans (le_max_right _ _))) hc.continuousOn
      (show x.1 ∈ Icc _ _ by
        rw [hid _ fun h => absurd h.1 (min_le_right _ _).not_gt,
          hid _ fun h => absurd h.2 (le_max_right _ _).not_gt]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨(s, x.2), Prod.ext hs rfl⟩

theorem shear_of_notMem (hη : 0 < η) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) {u : ℝ} {x : ℝ × ℝ}
    (hx : x ∉ Icc (0 : ℝ) 1 ×ˢ Icc (-η) (1 + η)) : shear η h₀ h₁ u x = x := by
  by_cases h : x.1 ∈ Ioo (0 : ℝ) 1
  · have h' : x.2 ∉ Icc (-η) (1 + η) := fun h' => hx ⟨Ioo_subset_Icc_self h, h'⟩
    have h₁ : η ≤ |x.2| ∧ η ≤ |x.2 - 1| := by
      by_contra hcon
      rw [not_and_or, not_le, not_le, abs_lt, abs_lt] at hcon
      rcases hcon with hcon | hcon <;> exact h' ⟨by linarith, by linarith⟩
    simp [shear, hat_of_le hη h₁.1, hat_of_le hη h₁.2]
  · exact shear_of_fixed (hi₀ _ h) (hi₁ _ h)

/-- **Shears are homeomorphisms.** -/
theorem isHomeomorph_shear (hη : 0 < η) (hη' : η ≤ 1 / 2) (hm₀ : StrictMono h₀)
    (hm₁ : StrictMono h₁) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁)
    (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s) (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsHomeomorph (shear η h₀ h₁ u) :=
  isHomeomorph_of_forall_notMem ((continuous_shear η hc₀ hc₁).comp (f := fun x => (u, x))
    (by fun_prop)) (bijective_shear hη hη' hm₀ hm₁ hc₀ hc₁ hi₀ hi₁ hu)
    (isCompact_Icc.prod isCompact_Icc) fun _ hx => shear_of_notMem hη hi₀ hi₁ hx

end FurtherTheorems.GraphHQFT.Thickening

end
