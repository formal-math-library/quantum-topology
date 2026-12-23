/-
Open annuli are thinned into neighbourhoods of their cores.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Thin annuli

## Main results

* `FurtherTheory.CutPieces.exists_thin_annulus`: an open annulus with the same core in a given
  neighbourhood of the core.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheory.CutPieces

/-- An open annulus is thinned into a neighbourhood of its core. -/
theorem exists_thin_annulus {S : Type*} [TopologicalSpace S] {b : Circle × ℝ → S}
    (hb : IsOpenEmbedding b) {W : Set S} (hW : IsOpen W) (h0 : ∀ z, b (z, 0) ∈ W) :
    ∃ b' : Circle × ℝ → S, IsOpenEmbedding b' ∧ range b' ⊆ W ∧ ∀ z, b' (z, 0) = b (z, 0) := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := (univ : Set Circle))
    (t := {(0 : ℝ)}) isCompact_univ isCompact_singleton (hW.preimage hb.continuous) (by
      rintro ⟨z, t⟩ ⟨-, rfl⟩
      exact h0 z)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1, (σ 0 : ℝ) = 0 :=
    ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph, by simp [orderIsoIooNegOneOne, Set.codRestrict]⟩
  have hσo : IsOpenEmbedding fun t : ℝ => ε * (σ t : ℝ) :=
    (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding)
  refine ⟨b ∘ Prod.map id fun t => ε * (σ t : ℝ), hb.comp (IsOpenEmbedding.id.prodMap hσo), ?_,
    fun z => by simp [hσ]⟩
  rintro _ ⟨⟨z, t⟩, rfl⟩
  refine huv (⟨hu (mem_univ z), hεv ?_⟩ : (z, ε * (σ t : ℝ)) ∈ u ×ˢ v)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
  exact mul_lt_of_lt_one_right hε (abs_lt.2 (σ t).2)

end FurtherTheory.CutPieces

end
