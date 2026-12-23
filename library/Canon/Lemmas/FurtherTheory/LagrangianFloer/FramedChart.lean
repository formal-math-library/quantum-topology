/-
The framed Lagrangians in the explicit chart of the twisted character variety.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians
import Canon.Lemmas.FurtherTheory.LagrangianFloer.BallComplement
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.FirstGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FactoringTuples

/-!
# The framed Lagrangians in the chart of the twisted character variety

The classes of the tuples near the representations of the closed surface form an open part of the
twisted character variety, which contains both framed Lagrangians.  In this part they consist of the
tuples which come from representations of the groups of the handlebodies.
-/

open Set Topology FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

/-- The part of the surface in the ball. -/
theorem ball_mem_inter_iff (x : ℂ × ℝ) : L.ball x ∈ U₀ ∩ U₁ ↔ x.2 = 0 := by
  rw [mem_inter_iff, (L.ball_mem_iff x).1, (L.ball_mem_iff x).2, le_antisymm_iff]

/-- The first Lagrangian in terms of the values at the generators of the surface. -/
theorem classOf_mem_fst_iff (ρ : TwistedRep L.sumGenerators) : L.classOf ρ ∈ L.fst.carrier ↔
    ∃ σ : FundamentalGroup U₀ ⟨L.basePoint, L.basePoint.2.1.1⟩ →* SL(2, ℂ), ∀ s : Fin g ⊕ Fin g,
      ρ.1 (L.sumGenerators (.of (s.map Fin.castSucc Fin.castSucc))) =
        σ (inclusionMap inter_subset_left _ (L.generators (.of s))) := by
  have hU : ∀ x, L.ball x ∈ U₀ ↔ 0 ≤ -1 * x.2 := fun x => (L.ball_mem_iff x).1.trans (by simp)
  have := pathConnectedSpace_surface h L.isOpenEmbedding_ball L.ball_mem_inter_iff
  have := pathConnectedSpace_half h.exists_homeomorph_fst.choose L.isOpenEmbedding_ball (by simp) hU
  exact (L.mem_fst_iff ρ).trans (TorusSum.exists_eq_comp_iff_values L.isOpenEmbedding_ball
    L.ball_mem_inter_iff TorusSum.isHalf_Iic hU inter_subset_left L.sumGenerators_castSucc ρ.1)

/-- The second Lagrangian in terms of the values at the generators of the surface. -/
theorem classOf_mem_snd_iff (ρ : TwistedRep L.sumGenerators) : L.classOf ρ ∈ L.snd.carrier ↔
    ∃ σ : FundamentalGroup U₁ ⟨L.basePoint, L.basePoint.2.1.2⟩ →* SL(2, ℂ), ∀ s : Fin g ⊕ Fin g,
      ρ.1 (L.sumGenerators (.of (s.map Fin.castSucc Fin.castSucc))) =
        σ (inclusionMap inter_subset_right _ (L.generators (.of s))) := by
  have hU : ∀ x, L.ball x ∈ U₁ ↔ 0 ≤ 1 * x.2 := fun x => (L.ball_mem_iff x).2.trans (by simp)
  have := pathConnectedSpace_surface h L.isOpenEmbedding_ball L.ball_mem_inter_iff
  have := pathConnectedSpace_half h.exists_homeomorph_snd.choose L.isOpenEmbedding_ball (by simp) hU
  exact (L.mem_snd_iff ρ).trans (TorusSum.exists_eq_comp_iff_values L.isOpenEmbedding_ball
    L.ball_mem_inter_iff TorusSum.isHalf_Ici hU inter_subset_right L.sumGenerators_castSucc ρ.1)

variable {N : Type} {m : N → SurfaceTuple g} (hm : range m = twistedNeighbourhood g)
  {r : N → TwistedRep L.sumGenerators} (hr : ∀ x, (r x).matrices = stabilise (m x))
include hm hr

/-- The first Lagrangian lies in the chart. -/
theorem image_fst : (L.classOf ∘ r) '' (m ⁻¹' factoringTuples
    ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom)) = L.fst.carrier :=
  Set.ext (L.isTwistedCharacterVariety.1.forall.2 fun ρ =>
    (mem_image_factoringTuples_iff L.isTwistedCharacterVariety.2.1 _ hm hr ρ).trans
      (L.classOf_mem_fst_iff ρ).symm)

/-- The second Lagrangian lies in the chart. -/
theorem image_snd : (L.classOf ∘ r) '' (m ⁻¹' factoringTuples
    ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom)) = L.snd.carrier :=
  Set.ext (L.isTwistedCharacterVariety.1.forall.2 fun ρ =>
    (mem_image_factoringTuples_iff L.isTwistedCharacterVariety.2.1 _ hm hr ρ).trans
      (L.classOf_mem_snd_iff ρ).symm)

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
