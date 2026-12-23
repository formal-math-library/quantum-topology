/-
The pair of Lagrangians of a Heegaard splitting.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianPair
import Canon.Lemmas.FurtherTheory.LagrangianFloer.BallComplement
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExplicitPair
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ImageLagrangian
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Chart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FactoringTuples

/-!
# The pair of Lagrangians of a Heegaard splitting

The classes of the representations which extend over a compression body of a Heegaard splitting form
a complex Lagrangian with a spin structure in the twisted character variety.
-/

open Set Topology FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y} {b : ℂ × ℝ → Y}

/-- **The two Lagrangians of a Heegaard splitting exist** in the twisted character variety of the
connected sum of the surface and a torus. -/
theorem exists_lagrangianPair (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (hb : IsOpenEmbedding b)
    (hbU : ∀ x, (b x ∈ U₀ ↔ x.2 ≤ 0) ∧ (b x ∈ U₁ ↔ 0 ≤ x.2)) {y : ↥((U₀ ∩ U₁) \ {b 0})}
    {φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) ⟨y, y.2.1⟩}
    {e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (TorusSum.part b (U₀ ∩ U₁) {1 / 2}) (TorusSum.inclusion b _ _ y)}
    (he : ∀ s : Fin g ⊕ Fin g, ∃ c : FundamentalGroup _ y,
      inclusionMap sdiff_subset y c = φ (.of s) ∧
      FundamentalGroup.map (TorusSum.inclusion b _ _) y c =
        e (.of (s.map Fin.castSucc Fin.castSucc))) :
    ∃ (A : LagrangianPair (g * 3)) (c : TwistedRep e → A.ambient),
      IsTwistedCharacterVariety A.form c ∧
      (∀ ρ, c ρ ∈ A.fst.carrier ↔
        ∃ σ : FundamentalGroup (TorusSum.part b U₀ (Iic (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
          (inclusionMap (TorusSum.part_mono b inter_subset_left
            (singleton_subset_iff.2 self_mem_Iic)) _)) ∧
      ∀ ρ, c ρ ∈ A.snd.carrier ↔
        ∃ σ : FundamentalGroup (TorusSum.part b U₁ (Ici (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
          (inclusionMap (TorusSum.part_mono b inter_subset_right
            (singleton_subset_iff.2 self_mem_Ici)) _) := by
  obtain ⟨M, _, _, _, _, σ, c, hσ, hc⟩ := exists_isTwistedCharacterVariety e
  obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ := exists_explicitPair h _ φ
  choose r hr using fun x => exists_matrices_eq e (stabilise_mem_twistedRepresentations
    (hm' ▸ mem_range_self x : m x ∈ twistedNeighbourhood g).1
    (hm' ▸ mem_range_self x : m x ∈ twistedNeighbourhood g).2)
  obtain ⟨h1, h2, h3⟩ := isOpenEmbedding_classOf hc hm hm' hr
  have h4 := fun x v w => (h3 x v w).trans (hf x v w).symm
  obtain ⟨L₀, hL₀⟩ := exists_carrier_eq_image hσ h1 h2 h4 A.fst
  obtain ⟨L₁, hL₁⟩ := exists_carrier_eq_image hσ h1 h2 h4 A.snd
  refine ⟨⟨L₀, L₁⟩, c, hc, fun ρ => ?_, fun ρ => ?_⟩
  · rw [exists_eq_comp_fst_iff h hb hbU he, hL₀, h₀]
    exact mem_image_factoringTuples_iff hc.2.1 _ hm' hr ρ
  · rw [exists_eq_comp_snd_iff h hb hbU he, hL₁, h₁]
    exact mem_image_factoringTuples_iff hc.2.1 _ hm' hr ρ

end FurtherTheory.LagrangianFloer

end
