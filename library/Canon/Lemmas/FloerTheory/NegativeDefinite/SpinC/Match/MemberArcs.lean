/-
Shorter straddles of the arcs of a member.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shorter straddles

An arc shorter than a turn that starts off a set `C` and is off a set `B` after its start, with
straddles of its ends that meet neither set elsewhere, has straddles inside them so short that the
four parameters with the ends lie in one turn and in the order of the arc.

## Main results

* `FloerTheory.NegativeDefinite.exists_shrunk_straddles`: the straddles.
-/

open Set Filter
open scoped Real Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} {n : ℕ}

/-- **Shorter straddles.** -/
theorem exists_shrunk_straddles {e : Fin n → Circle → S} {B C : Set S}
    {α β u₀ u₁ w₀ w₁ : Fin n → ℝ}
    (hαc : ∀ k, e k (Circle.exp (α k)) ∉ C)
    (hlen : ∀ k, |β k - α k| < 2 * π)
    (harc : ∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k → e k (Circle.exp r) ∉ B)
    (hu₀₁ : ∀ k, (u₀ k - α k) * (u₁ k - α k) < 0) (hw₀₁ : ∀ k, (w₀ k - β k) * (w₁ k - β k) < 0)
    (hxarc : ∀ k, ∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → e k (Circle.exp r) ∉ B ∪ C)
    (hvarc : ∀ k, ∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → e k (Circle.exp r) ∉ B ∪ C)
    (hu : ∀ k, 0 < (u₁ k - α k) * (β k - α k)) (hw : ∀ k, 0 < (w₁ k - β k) * (β k - α k)) :
    ∃ u₀' u₁' w₀' w₁' : Fin n → ℝ,
      (∀ k, (u₀' k - α k) * (β k - α k) < 0) ∧
      (∀ k, 0 < (u₁' k - α k) * (β k - α k) ∧ (u₁' k - β k) * (β k - α k) < 0) ∧
      (∀ k, 0 < (w₀' k - α k) * (β k - α k) ∧ (w₀' k - β k) * (β k - α k) < 0) ∧
      (∀ k, 0 < (w₁' k - β k) * (β k - α k)) ∧ (∀ k, |w₁' k - u₀' k| < 2 * π) ∧
      (∀ k, ∀ r ∈ uIcc (u₀' k) (w₁' k), r ≠ α k → e k (Circle.exp r) ∉ B) ∧
      (∀ k, ∀ r ∈ uIcc (u₀' k) (u₁' k), e k (Circle.exp r) ∉ C) ∧
      (∀ k, ∀ r ∈ uIcc (w₀' k) (w₁' k), r ≠ β k → e k (Circle.exp r) ∉ C) ∧
      (∀ k, (u₀' k - α k) * (u₁' k - α k) < 0 ∧ (w₀' k - β k) * (w₁' k - β k) < 0) ∧
      (∀ k, ∀ r ∈ uIcc (u₀' k) (u₁' k), r ≠ α k → e k (Circle.exp r) ∉ B ∪ C) ∧
      (∀ k, ∀ r ∈ uIcc (w₀' k) (w₁' k), r ≠ β k → e k (Circle.exp r) ∉ B ∪ C) ∧
      ∀ k (x : ℝ), 0 < (u₁' k - α k) * x ↔ 0 < (u₁ k - α k) * x := by
  have hd : ∀ k, β k - α k ≠ 0 := fun k h => by simpa [h] using hu k
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 ∧ ∀ k, δ * |u₁ k - α k| < |β k - α k| ∧
      δ * |w₀ k - β k| < |β k - α k| ∧
      δ * |u₀ k - α k| + δ * |w₁ k - β k| < 2 * π - |β k - α k| := by
    refine eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds one_pos).and (eventually_all.2 fun k => ?_))
    have hsmall : ∀ A C : ℝ, 0 < C → ∀ᶠ δ in 𝓝 (0 : ℝ), δ * A < C := fun A C hC =>
      ((continuous_id.mul (continuous_const (y := A))).tendsto' 0 0 (zero_mul A)).eventually
        (eventually_lt_nhds hC)
    filter_upwards [hsmall |u₁ k - α k| _ (abs_pos.2 (hd k)),
      hsmall |w₀ k - β k| _ (abs_pos.2 (hd k)),
      hsmall (|u₀ k - α k| + |w₁ k - β k|) _ (sub_pos.2 (hlen k))] with δ h₁ h₂ h₃
    exact ⟨h₁, h₂, by rwa [← mul_add]⟩
  obtain ⟨δ, (hδ : 0 < δ), hδ₁, hδk⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hsub : ∀ {p : ℝ} {a b : ℝ}, (a - p) * (b - p) < 0 →
      uIcc (p + δ * (a - p)) (p + δ * (b - p)) ⊆ uIcc a b := by
    intro p a b h
    rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [uIcc_of_ge (show b ≤ a by linarith), uIcc_of_ge (by nlinarith)]
      exact Icc_subset_Icc (by nlinarith) (by nlinarith)
    · rw [uIcc_of_le (show a ≤ b by linarith), uIcc_of_le (by nlinarith)]
      exact Icc_subset_Icc (by nlinarith) (by nlinarith)
  refine ⟨fun k => α k + δ * (u₀ k - α k), fun k => α k + δ * (u₁ k - α k),
    fun k => β k + δ * (w₀ k - β k), fun k => β k + δ * (w₁ k - β k), ?_⟩
  -- the two directions of the arc
  have hcase : ∀ k, (0 < β k - α k ∧ u₀ k - α k < 0 ∧ 0 < u₁ k - α k ∧ w₀ k - β k < 0 ∧
      0 < w₁ k - β k) ∨ (β k - α k < 0 ∧ 0 < u₀ k - α k ∧ u₁ k - α k < 0 ∧ 0 < w₀ k - β k ∧
      w₁ k - β k < 0) := fun k => by
    rcases lt_or_gt_of_ne (hd k) with h | h
    · have h₁ : u₁ k - α k < 0 := by nlinarith [hu k]
      have h₂ : w₁ k - β k < 0 := by nlinarith [hw k]
      exact Or.inr ⟨h, by nlinarith [hu₀₁ k], h₁, by nlinarith [hw₀₁ k], h₂⟩
    · have h₁ : 0 < u₁ k - α k := by nlinarith [hu k]
      have h₂ : 0 < w₁ k - β k := by nlinarith [hw k]
      exact Or.inl ⟨h, by nlinarith [hu₀₁ k], h₁, by nlinarith [hw₀₁ k], h₂⟩
  have hin₀ := fun k => hsub (hu₀₁ k)
  have hin₁ := fun k => hsub (hw₀₁ k)
  have hrange : ∀ k r, r ∈ uIcc (α k + δ * (u₀ k - α k)) (β k + δ * (w₁ k - β k)) →
      r ∈ uIcc (α k + δ * (u₀ k - α k)) (α k + δ * (u₁ k - α k)) ∨ r ∈ uIcc (α k) (β k) ∨
      r ∈ uIcc (β k + δ * (w₀ k - β k)) (β k + δ * (w₁ k - β k)) := fun k r hr => by
    rcases hcase k with ⟨hd', h₁, h₂, h₃, h₄⟩ | ⟨hd', h₁, h₂, h₃, h₄⟩
    · have := mul_neg_of_pos_of_neg hδ h₁
      have := mul_pos hδ h₂
      have := mul_neg_of_pos_of_neg hδ h₃
      have := mul_pos hδ h₄
      rw [uIcc_of_le (by linarith)] at hr
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      rcases le_or_gt r (α k) with h | h
      · exact Or.inl ⟨hr.1, by linarith⟩
      rcases le_or_gt r (β k) with h' | h'
      exacts [Or.inr (Or.inl ⟨h.le, h'⟩), Or.inr (Or.inr ⟨by linarith, hr.2⟩)]
    · have := mul_pos hδ h₁
      have := mul_neg_of_pos_of_neg hδ h₂
      have := mul_pos hδ h₃
      have := mul_neg_of_pos_of_neg hδ h₄
      rw [uIcc_of_ge (by linarith)] at hr
      rw [uIcc_of_ge (by linarith), uIcc_of_ge (by linarith), uIcc_of_ge (by linarith)]
      rcases le_or_gt r (α k) with h | h
      · rcases le_or_gt (β k) r with h' | h'
        exacts [Or.inr (Or.inl ⟨h', h⟩), Or.inr (Or.inr ⟨hr.1, by linarith⟩)]
      · exact Or.inl ⟨by linarith, hr.2⟩
  refine ⟨fun k => ?_, fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, fun k => ?_, fun k => ?_,
    fun k r hr hne => ?_, fun k r hr => ?_,
    fun k r hr hne hC => hvarc k r (hin₁ k hr) hne (Or.inr hC), fun k => ⟨?_, ?_⟩,
    fun k r hr => hxarc k r (hin₀ k hr), fun k r hr => hvarc k r (hin₁ k hr), fun k x => ?_⟩
  any_goals simp only [add_sub_cancel_left, mul_assoc]
  · exact mul_neg_of_pos_of_neg hδ (by rcases hcase k with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> nlinarith)
  · exact mul_pos hδ (hu k)
  · obtain ⟨h, -, -⟩ := hδk k
    rcases hcase k with ⟨hd', -, h₂, -⟩ | ⟨hd', -, h₂, -⟩
    · rw [abs_of_pos h₂, abs_of_pos hd'] at h
      exact mul_neg_of_neg_of_pos (by linarith) hd'
    · rw [abs_of_neg h₂, abs_of_neg hd'] at h
      exact mul_neg_of_pos_of_neg (by linarith) hd'
  · obtain ⟨-, h, -⟩ := hδk k
    rcases hcase k with ⟨hd', -, -, h₂, -⟩ | ⟨hd', -, -, h₂, -⟩
    · rw [abs_of_neg h₂, abs_of_pos hd'] at h
      exact mul_pos (by linarith) hd'
    · rw [abs_of_pos h₂, abs_of_neg hd'] at h
      exact mul_pos_of_neg_of_neg (by linarith) hd'
  · exact mul_neg_of_pos_of_neg hδ
      (by rcases hcase k with ⟨a, -, -, b, -⟩ | ⟨a, -, -, b, -⟩ <;> nlinarith)
  · exact mul_pos hδ (hw k)
  · obtain ⟨-, -, h⟩ := hδk k
    have h₁ := abs_add_le (β k - α k) (δ * (w₁ k - β k) - δ * (u₀ k - α k))
    have h₂ := abs_sub (δ * (w₁ k - β k)) (δ * (u₀ k - α k))
    rw [abs_mul, abs_mul, abs_of_pos hδ] at h₂
    rw [show β k + δ * (w₁ k - β k) - (α k + δ * (u₀ k - α k)) =
      β k - α k + (δ * (w₁ k - β k) - δ * (u₀ k - α k)) by ring]
    linarith
  · rcases hrange k r hr with h | h | h
    · exact fun hB => hxarc k r (hin₀ k h) hne (Or.inl hB)
    · exact harc k r h hne
    · rcases eq_or_ne r (β k) with rfl | hrβ
      · exact harc k _ right_mem_uIcc hne
      · exact fun hB => hvarc k r (hin₁ k h) hrβ (Or.inl hB)
  · rcases eq_or_ne r (α k) with rfl | hrα
    · exact hαc k
    · exact fun hC => hxarc k r (hin₀ k hr) hrα (Or.inr hC)
  · nlinarith [mul_neg_of_pos_of_neg (mul_pos hδ hδ) (hu₀₁ k)]
  · nlinarith [mul_neg_of_pos_of_neg (mul_pos hδ hδ) (hw₀₁ k)]
  · exact mul_pos_iff_of_pos_left hδ

end FloerTheory.NegativeDefinite
