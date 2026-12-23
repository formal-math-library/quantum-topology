/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickCone
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Germ
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Piece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Prolong

/-!
# Arcs cut off at the boundary of a piece

An arc runs in a piece of a manifold and ends on its boundary.  A part of it is an arc of a larger
graph, which goes on beyond its end in a box that leaves the piece straight.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.CutArc`: this position of the boxes.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.CutArc.eventually_mem_range_iff`: where the longer box leaves
  the piece.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {j : V.W → W.W} {F E : Set Bool} {A : ℝ × ℝ × ℝ → V.W}
  {B : ℝ × ℝ × ℝ → W.W} {T : Bool → ℝ × ℝ × ℝ → W.W}

/-- **An arc cut off at the boundary of a piece**: the arc `A` of the piece runs along the arc `B`,
which goes on beyond its ends in `E` in boxes that leave the piece at a sixth of its length. -/
structure CutArc (j : V.W → W.W) (F E : Set Bool) (A : ℝ × ℝ × ℝ → V.W) (B : ℝ × ℝ × ℝ → W.W)
    (T : Bool → ℝ × ℝ × ℝ → W.W) : Prop where
  disjoint : Disjoint F E
  isThick_left : IsThick V (F ∪ E) A
  isThick : IsThick W F B
  hasTails : HasTails B E T
  mem_interior : ∀ p ∈ box, B p ∈ interior (range j)
  mem_range_iff : ∀ e ∈ E, ∀ p ∈ FurtherTheorems.GraphHQFT.column, inward e p.2.1 ∈ Icc (-(1 / 6)) 0 →
    ∀ᶠ q in 𝓝 p, T e q ∈ range j ↔ -(1 / 6) ≤ inward e q.2.1
  exists_line : ∀ u ∈ Icc (0 : ℝ) 1, ∃ b ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    ∃ t ∈ Icc (0 : ℝ) 1, j (A (1 / 2, t, b * z)) = B (1 / 2, u, z) ∧
      (t = u ∨ ∃ e ∈ E, |u - level e| < 1 / 2 ∧ |t - level e| < 1 / 2)
  exists_tail : ∀ e ∈ E, ∀ u, inward e u ∈ Icc (-(1 / 6)) 0 → ∃ t ∈ Icc (0 : ℝ) 1,
    j (A (mid t)) = T e (mid u) ∧
      SameRay ℝ (speed fun z => j (A (1 / 2, t, z))) (speed fun z => T e (1 / 2, u, z))

theorem mem_within_iff_inward {F : Set Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ within F ↔ ∀ e ∈ F, 0 ≤ inward e p.2.1 := by
  simp [within, inward, Bool.forall_bool]

namespace CutArc

variable (h : CutArc j F E A B T)

include h

/-- The longer box leaves the piece at its ends. -/
theorem eventually_mem_range_iff {v : ℝ → ℝ} (hv : IsStretch E v) :
    ∀ᶠ p in 𝓝ˢ box, p ∈ within F → ((prolonged B T ∘ lift v) p ∈ range j ↔ p ∈ within E) := by
  have hD := h.hasTails.isThick h.isThick h.disjoint hv
  have hl : Continuous (lift v) := (contDiff_lift hv.contDiff).continuous
  rw [eventually_nhdsSet_iff_forall]
  intro p hp
  have hcol : lift v p ∈ FurtherTheorems.GraphHQFT.column := ⟨hp.1, trivial, hp.2.2⟩
  by_cases h₀ : ∃ e ∈ E, inward e (v p.2.1) ≤ 0
  · -- the part in a continuation
    obtain ⟨e, he, h₀⟩ := h₀
    have h₁ : -(1 / 6) ≤ inward e (v p.2.1) := by
      rw [← hv.inward_level e he, hv.inward_le_inward_iff, inward_eq_zero_iff.2 rfl]
      exact inward_nonneg hp e
    have h₂ : prolonged B T =ᶠ[𝓝 (lift v p)] T e := by
      rcases h₀.lt_or_eq with h₀ | h₀
      · exact prolonged_eventuallyEq_tail h₀
      · refine (h.hasTails.eventuallyEq hcol fun e' => ?_).trans
          (h.hasTails.eventually_eq e he _ hcol h₀).symm
        obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
        · exact h₀.ge
        · rw [inward_not]
          exact sub_nonneg.2 (h₀.trans_le zero_le_one)
    have h₃ := hl.continuousAt.eventually (h.mem_range_iff e he _ hcol ⟨h₁, h₀⟩)
    have h₄ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, 0 < inward (!e) q.2.1 := by
      have h₅ : inward e (1 / 2) = 1 / 2 := by cases e <;> norm_num [inward]
      have h₆ : 0 < inward (!e) p.2.1 := by
        by_contra h₆
        rw [inward_not] at h₆
        have := (hv.inward_le_inward_iff (e := e) (t := 1 / 2) (t' := p.2.1)).2 (by linarith)
        rw [hv.half] at this
        linarith
      exact (isOpen_Ioi.preimage (continuous_inward !e)).eventually_mem h₆
    filter_upwards [hl.continuousAt.eventually h₂, h₃, h₄] with q h₂ h₃ h₄ hqF
    rw [comp_apply, h₂, h₃, mem_within_iff_inward, ← hv.inward_level e he, lift,
      hv.inward_le_inward_iff,
      inward_eq_zero_iff.2 rfl]
    refine ⟨fun hq e' he' => ?_, fun hq => hq e he⟩
    obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
    exacts [hq, h₄.le]
  · push Not at h₀
    have h₀' : ∀ e, 0 ≤ inward e (v p.2.1) := fun e => by
      by_cases he : e ∈ E
      · exact (h₀ e he).le
      · have := hv.inward_le_inward_iff.2 ((inward_eq_zero_iff.2 rfl).trans_le (inward_nonneg hp e))
        rwa [hv.eq_self_of_notMem he (by rw [inward_eq_zero_iff.2 rfl]; norm_num),
          inward_eq_zero_iff.2 rfl] at this
    have h₁ : (prolonged B T ∘ lift v) p ∈ interior (range j) := by
      rw [comp_apply, prolonged_of_mem h₀']
      exact h.mem_interior _ ⟨hp.1, ⟨h₀' false, sub_nonneg.1 (h₀' true)⟩, hp.2.2⟩
    have h₂ := (hD.contMDiffWithinAt hp).continuousWithinAt.eventually_mem
      (isOpen_interior.mem_nhds h₁)
    have h₃ : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ e, e ∈ E → 0 < inward e q.2.1 := by
      refine eventually_all.2 fun e => ?_
      by_cases he : e ∈ E
      · refine ((isOpen_Ioi.preimage (continuous_inward e)).eventually_mem
          (show 0 < _ from (inward_nonneg hp e).lt_of_ne' fun h₂ => ?_)).mono fun q hq _ => hq
        have := h₀ e he
        rw [inward_eq_zero_iff.1 h₂, hv.inward_level e he] at this
        norm_num at this
      · exact Eventually.of_forall fun q h => (he h).elim
    filter_upwards [eventually_nhdsWithin_iff.1 h₂, h₃] with q h₂ h₃ hqF
    exact iff_of_true (interior_subset (h₂ hqF)) (mem_within_iff_inward.2 fun e he => (h₃ e he).le)

end CutArc

end FurtherTheorems.GraphHQFT.Thickening

end
