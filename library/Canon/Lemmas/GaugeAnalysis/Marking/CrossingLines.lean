/-
Two lines that cross are no submanifold.
-/
import Mathlib.Topology.Order.IntermediateValue
import Canon.TopManifold.Submanifold

/-!
# Crossing lines

Two lines of space that cross are no submanifold at the crossing: a curve through it meets at most
two of the four rays.

## Main definitions

* `GaugeAnalysis.Marking.crossing`: the two lines.

## Main results

* `GaugeAnalysis.Marking.not_hasFlatChartAt_crossing`.
-/

open scoped Topology
open Set Metric

namespace GaugeAnalysis.Marking

/-- The first two axes of space. -/
def crossing : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 * x 1 = 0 ∧ x 2 = 0}

/-- Near the origin the two lines are no submanifold of dimension one. -/
theorem not_hasFlatChartAt_crossing : ¬ TopManifold.HasFlatChartAt 3 1 crossing 0 := by
  rintro ⟨Φ, h0, hΦ⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ 0) (Φ.map_source h0)
  -- the curve through the crossing that the chart gives
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Φ 0 + t • EuclideanSpace.single 0 1
  have hc : ∀ t, |t| < δ → c t ∈ Φ.target := fun t ht => hb (by simpa [c, norm_smul] using ht)
  have hl : ∀ x ∈ Φ.source ∩ crossing, Φ x 1 = 0 ∧ Φ x 2 = 0 := fun x hx => by
    have h : Φ x ∈ Φ.target ∩ TopManifold.coordPlane 3 1 := hΦ ▸ mem_image_of_mem _ hx
    exact ⟨h.2 1 le_rfl, h.2 2 one_le_two⟩
  have h00 := hl 0 ⟨h0, by simp [crossing]⟩
  have hγ : ∀ t, |t| < δ → Φ.symm (c t) ∈ crossing ∧ (Φ.symm (c t) = 0 → t = 0) := fun t ht => by
    have h : c t ∈ Φ '' (Φ.source ∩ crossing) := by
      rw [hΦ]
      refine ⟨hc t ht, fun i hi => ?_⟩
      fin_cases i
      · simp at hi
      · simpa [c] using h00.1
      · simpa [c] using h00.2
    obtain ⟨x, hx, hxe⟩ := h
    refine ⟨by simpa [← hxe, Φ.left_inv hx.1] using hx.2, fun e => ?_⟩
    have := congrArg Φ e
    rw [Φ.right_inv (hc t ht)] at this
    simpa [c] using this
  have hγc : ContinuousOn (fun t => Φ.symm (c t)) {t | |t| < δ} :=
    Φ.symm.continuousOn.comp (by fun_prop) hc
  -- on either side of the crossing the curve stays on one ray
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ a b, |a| < δ → |b| < δ → 0 < a * b →
      0 < (Φ.symm (c a) 0 + σ * Φ.symm (c a) 1) * (Φ.symm (c b) 0 + σ * Φ.symm (c b) 1) := by
    intro σ hσ a b ha hb hab
    by_contra hneg
    have hm : uIcc a b ⊆ {t | |t| < δ} := fun t ht => by
      rw [mem_uIcc] at ht
      rw [mem_ofPred_eq, abs_lt] at *
      rcases ht with ht | ht <;> constructor <;> linarith
    obtain ⟨t, ht, h⟩ := intermediate_value_uIcc
      (f := fun t => Φ.symm (c t) 0 + σ * Φ.symm (c t) 1) (a := a) (b := b)
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hγc.mono hm)).add (continuousOn_const.mul
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn (hγc.mono hm))))
      (show (0 : ℝ) ∈ _ by
        rw [mem_uIcc]
        rcases mul_nonpos_iff.1 (not_lt.1 hneg) with h | h
        · exact .inr ⟨h.2, h.1⟩
        · exact .inl ⟨h.1, h.2⟩)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hγ t (hm ht)
    have h4 : Φ.symm (c t) = 0 := by
      have hσ' : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      dsimp only at h
      ext i
      fin_cases i
      · exact (mul_eq_zero.1 h1).elim id fun e => by simpa [e] using h
      · exact (mul_eq_zero.1 h1).elim (fun e => by simpa [e, hσ'] using h) id
      · exact h2
    rw [h3 h4, mem_uIcc] at ht
    rcases ht with ht | ht <;> nlinarith
  -- three points near the crossing on different rays
  obtain ⟨ρ, hρ, hn⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Φ.open_source.mem_nhds h0)
    ((Φ.continuousAt h0).preimage_mem_nhds (ball_mem_nhds _ hδ)))
  have key : ∀ x ∈ crossing, ‖x‖ < ρ → ∃ t, |t| < δ ∧ Φ.symm (c t) = x := fun x hx hxρ => by
    obtain ⟨hs, hd⟩ := hn (mem_ball_zero_iff.2 hxρ)
    have h := hl x ⟨hs, hx⟩
    refine ⟨Φ x 0 - Φ 0 0, ?_, ?_⟩
    · have := PiLp.norm_apply_le (Φ x - Φ 0) 0
      exact this.trans_lt (by simpa [dist_eq_norm] using hd)
    · rw [show c (Φ x 0 - Φ 0 0) = Φ x by ext i; fin_cases i <;> simp [c, h, h00], Φ.left_inv hs]
  have hr : ‖(ρ / 2 : ℝ)‖ < ρ := by rw [Real.norm_of_nonneg (half_pos hρ).le]; exact half_lt_self hρ
  obtain ⟨t₁, h₁, e₁⟩ := key (.single 0 (ρ / 2)) (by simp [crossing]) (by simpa using hr)
  obtain ⟨t₂, h₂, e₂⟩ := key (.single 0 (-(ρ / 2))) (by simp [crossing]) (by simpa using hr)
  obtain ⟨t₃, h₃, e₃⟩ := key (.single 1 (ρ / 2)) (by simp [crossing]) (by simpa using hr)
  have ht : ∀ {t x}, x ≠ 0 → Φ.symm (c t) = x → t ≠ 0 := fun hx e h => hx <| by
    rw [← e, h, show c 0 = Φ 0 by simp [c], Φ.left_inv h0]
  have hρ' : ¬ ρ / 2 * (ρ / 2) < 0 := not_lt.2 (mul_self_nonneg _)
  have k₁ := mt (side 1 (.inl rfl) t₁ t₂ h₁ h₂) (by simpa [e₁, e₂] using hρ')
  have k₂ := mt (side (-1) (.inr rfl) t₁ t₃ h₁ h₃) (by simpa [e₁, e₃] using hρ')
  have k₃ := mt (side 1 (.inl rfl) t₂ t₃ h₂ h₃) (by simpa [e₂, e₃] using hρ')
  have n₁ := ht (by simpa using hρ.ne') e₁
  have n₂ := ht (by simpa using hρ.ne') e₂
  have n₃ := ht (by simpa using hρ.ne') e₃
  have h := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    ((not_lt.1 k₁).lt_of_ne (mul_ne_zero n₁ n₂)) ((not_lt.1 k₂).lt_of_ne (mul_ne_zero n₁ n₃)))
    ((not_lt.1 k₃).lt_of_ne (mul_ne_zero n₂ n₃))
  linarith [sq_nonneg (t₁ * t₂ * t₃)]

end GaugeAnalysis.Marking
