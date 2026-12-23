/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Line

/-!
# Two boxes on the same lines

Two embedded boxes consist of the same lines with the same ends.  Then the long sides of the second
one are those of the first with other heights, which are continuous and increase on every line.

## Main results

* `FurtherTheorems.GraphHQFT.exists_heights`: the heights.
-/

open Function Set
open HQFTExterior (arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The heights in a box of the points of another box on the same lines.** -/
theorem exists_heights {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j n : ℝ × ℝ × ℝ → Y}
    (hj : ContinuousOn j box) (hj' : InjOn j box) (hn : ContinuousOn n box) (hn' : InjOn n box)
    (h : ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, n p = j (p.1, t, p.2.2))
    (h₀ : ∀ p ∈ box, p.2.1 = 0 ∨ p.2.1 = 1 → n p = j p) :
    ∃ θ : C(arcOuter, I), (∀ p : arcOuter, n p = j (atHeight p (θ p))) ∧
      (∀ p, θ (atHeight p 0) = 0) ∧ (∀ p, θ (atHeight p 1) = 1) ∧
        ∀ p, StrictMono fun t => θ (atHeight p t) := by
  choose! t ht e using h
  let θ : arcOuter → I := fun p => ⟨t p, ht p p.2.1⟩
  have hθ : ∀ p : arcOuter, n p = j (atHeight p (θ p)) := fun p => e p p.2.1
  have hJ : Continuous fun p : arcOuter => j p :=
    hj.comp_continuous continuous_subtype_val fun p => p.2.1
  have hJ' : Injective fun p : arcOuter => j p := fun p q h => Subtype.ext (hj' p.2.1 q.2.1 h)
  have hc : Continuous fun p => atHeight p (θ p) :=
    (hJ.isClosedEmbedding hJ').isEmbedding.continuous_iff.2
      ((hn.comp_continuous continuous_subtype_val fun p => p.2.1).congr hθ)
  have hend : ∀ p : arcOuter, outerHeight p = 0 ∨ outerHeight p = 1 → θ p = outerHeight p :=
    fun p hp => congrArg outerHeight (hJ' ((hθ p).symm.trans
      (h₀ p p.2.1 (hp.imp (congrArg Subtype.val) (congrArg Subtype.val)))))
  have hz : ∀ p, θ (atHeight p 0) = 0 := fun p => hend (atHeight p 0) (.inl rfl)
  have ho : ∀ p, θ (atHeight p 1) = 1 := fun p => hend (atHeight p 1) (.inr rfl)
  have hcθ : Continuous θ := continuous_outerHeight.comp hc
  refine ⟨⟨θ, hcθ⟩, hθ, hz, ho, fun p => ?_⟩
  refine Continuous.strictMono_of_inj_boundedOrder (hcθ.comp
    (continuous_atHeight.comp (continuous_const.prodMk continuous_id))) ?_ fun s s' hs => ?_
  · exact (hz p).trans_le (θ (atHeight p 1)).2.1
  · have hs : θ (atHeight p s) = θ (atHeight p s') := hs
    have := (hθ (atHeight p s)).trans ((congrArg (fun t => j (atHeight p t)) hs).trans
      (hθ (atHeight p s')).symm)
    exact congrArg outerHeight (Subtype.ext (hn' (atHeight p s).2.1 (atHeight p s').2.1 this))

end FurtherTheorems.GraphHQFT

end
