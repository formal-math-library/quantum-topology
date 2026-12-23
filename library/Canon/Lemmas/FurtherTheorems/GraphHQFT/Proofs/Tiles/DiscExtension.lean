/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.DiscShrink

/-!
# Extending discs in a surface

A disc in a surface that is given near the closed unit ball of a plane is part of an open embedding
of the whole plane, with values in any neighbourhood of the disc.

## Main results

* `FurtherTheorems.GraphHQFT.exists_isOpenEmbedding_eqOn_closedBall`: the extension.
-/

open Set Function Metric Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Contraction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}

/-- A contraction of the space into the ball of radius `R` that fixes the unit ball. -/
def contraction (R : ℝ) (p : V) : V :=
  open scoped Classical in if ‖p‖ ≤ 1 then p else Surface.radialShrinkTo R p

theorem contraction_of_le {p : V} (hp : ‖p‖ ≤ 1) : contraction R p = p :=
  if_pos hp

theorem norm_contraction_lt (hR : 1 < R) (p : V) : ‖contraction R p‖ < R := by
  rw [contraction]
  split_ifs with hp
  · exact hp.trans_lt hR
  · exact Surface.norm_radialShrinkTo_lt hR p

theorem continuous_contraction (hR : 1 < R) : Continuous (contraction R : V → V) :=
  continuous_id.if_le (Surface.continuous_radialShrinkTo hR) continuous_norm continuous_const
    fun _ hp => (Surface.radialShrinkTo_of_norm_eq_one hR hp).symm

theorem contraction_injective (hR : 1 < R) : Injective (contraction R : V → V) := by
  have hmix : ∀ {p q : V}, ‖p‖ ≤ 1 → ¬‖q‖ ≤ 1 → p ≠ Surface.radialShrinkTo R q := by
    intro p q hp hq e
    have h1 : ¬‖Surface.radialShrinkTo R q‖ < 1 := fun h =>
      hq ((Surface.norm_radialShrinkTo_lt_one_iff hR q).1 h).le
    have hp1 : ‖p‖ = 1 := le_antisymm hp (e ▸ not_lt.1 h1)
    rw [← Surface.radialShrinkTo_of_norm_eq_one hR hp1] at e
    exact hq ((Surface.isOpenEmbedding_radialShrinkTo hR).injective e ▸ hp)
  intro p q e
  rw [contraction, contraction] at e
  split_ifs at e with hp hq hq
  · exact e
  · exact absurd e (hmix hp hq)
  · exact absurd e.symm (hmix hq hp)
  · exact (Surface.isOpenEmbedding_radialShrinkTo hR).injective e

end Contraction

variable {V S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Injective maps from a plane to a surface are open embeddings. -/
theorem isOpenEmbedding_of_injective (hV : Module.finrank ℝ V = 2) {m : V → S} (hm : Continuous m)
    (hi : Injective m) : IsOpenEmbedding m :=
  .of_continuous_injective_isOpenMap hm hi
    (Brouwer.isOpenMap_of_continuous_of_injective (by rw [hV, finrank_euclideanSpace_fin])
      continuous_id injective_id (fun p => ⟨OpenPartialHomeomorph.refl V, mem_univ p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hm hi)

/-- **Extending a disc.** -/
theorem exists_isOpenEmbedding_eqOn_closedBall (hV : Module.finrank ℝ V = 2) {D : V → S} {U : Set V}
    (hU : IsOpen U) (hU1 : closedBall 0 1 ⊆ U) (hD : ContinuousOn D U) (hi : InjOn D U) :
    ∃ D' : V → S, IsOpenEmbedding D' ∧ range D' ⊆ D '' U ∧ EqOn D' D (closedBall 0 1) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : V) 1).exists_thickening_subset_open hU hU1
  have hR : 1 < 1 + δ := by linarith
  have hmem : ∀ p : V, contraction (1 + δ) p ∈ U := fun p => hδU <| by
    rw [thickening_closedBall hδ zero_le_one (0 : V), add_comm]
    exact mem_ball_zero_iff.2 (norm_contraction_lt hR p)
  refine ⟨D ∘ contraction (1 + δ), isOpenEmbedding_of_injective hV
    (hD.comp_continuous (continuous_contraction hR) hmem) fun p q h =>
      contraction_injective hR (hi (hmem p) (hmem q) h), ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem D (hmem p)
  · rw [comp_apply, contraction_of_le (mem_closedBall_zero_iff.1 hp)]

end FurtherTheorems.GraphHQFT

end
