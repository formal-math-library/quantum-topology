/-
Representations that extend over the compression bodies of a Heegaard splitting.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.FirstGenerators
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.KernelCovering

/-!
# The compression bodies of a Heegaard splitting

Let the surface `Σ` of a Heegaard splitting split a ball into two half balls.  The surface and the
handlebodies stay path connected without the centre of the ball.  So a representation of the group
of `Σ# ∖ {w}` extends over a compression body without the line over `w` if and only if its values at
the generators of `π₁(Σ)` come from the handlebody.
-/

open Set Topology FarTopology.SkeinFloer

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U U₀ U₁ : Set Y}
  {b : ℂ × ℝ → Y} {ε : ℝ}

/-- The surface without the centre of the ball is path connected. -/
theorem pathConnectedSpace_surface (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (hb : IsOpenEmbedding b)
    (hV : ∀ x, b x ∈ U₀ ∩ U₁ ↔ x.2 = 0) :
    PathConnectedSpace ↥((U₀ ∩ U₁) \ {b 0}) := by
  have := h.isOfType_inter.pathConnectedSpace
  refine isPathConnected_iff_pathConnectedSpace.1 (TorusSum.isPathConnected_diff_centre
    hb (isPathConnected_iff_pathConnectedSpace.2 inferInstance) ((hV 0).2 rfl) ?_)
  have h1 : {x : ℂ × ℝ | x ≠ 0 ∧ b x ∈ U₀ ∩ U₁} = (fun z : ℂ => (z, (0 : ℝ))) '' {0}ᶜ := by
    ext x
    rw [mem_ofPred_eq, hV]
    exact ⟨fun hx => ⟨x.1, fun h0 => hx.1 (Prod.ext h0 hx.2), Prod.ext rfl hx.2.symm⟩,
      fun ⟨z, hz, hx⟩ => hx ▸ ⟨fun h0 => hz (congrArg Prod.fst h0), rfl⟩⟩
  rw [h1]
  exact (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0).image (by fun_prop)

/-- A handlebody without the centre of the ball is path connected. -/
theorem pathConnectedSpace_half (e : U ≃ₜ Manifold3.handlebody g) (hb : IsOpenEmbedding b)
    (hε : ε ≠ 0)
    (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) : PathConnectedSpace ↥(U \ {b 0}) := by
  have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
  have : PathConnectedSpace U := e.symm.surjective.pathConnectedSpace e.symm.continuous
  refine isPathConnected_iff_pathConnectedSpace.1 (TorusSum.isPathConnected_diff_centre
    hb (isPathConnected_iff_pathConnectedSpace.2 inferInstance) ((hU 0).2 (by simp)) ?_)
  simp_rw [hU]
  exact (TorusSum.isSimplyConnected_halfSpace hε).isPathConnected

variable (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (hb : IsOpenEmbedding b)
  (hbU : ∀ x, (b x ∈ U₀ ↔ x.2 ≤ 0) ∧ (b x ∈ U₁ ↔ 0 ≤ x.2)) {y : ↥((U₀ ∩ U₁) \ {b 0})}
  {a : Fin g ⊕ Fin g → FundamentalGroup ↥(U₀ ∩ U₁) ⟨y, y.2.1⟩}
  {e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
    (TorusSum.part b (U₀ ∩ U₁) {1 / 2}) (TorusSum.inclusion b _ _ y)}
  (he : ∀ s, ∃ c : FundamentalGroup _ y, inclusionMap sdiff_subset y c = a s ∧
    FundamentalGroup.map (TorusSum.inclusion b _ _) y c =
      e (.of (s.map Fin.castSucc Fin.castSucc)))
  {H : Type*} [Group H] (ρ : FundamentalGroup (TorusSum.part b (U₀ ∩ U₁) {1 / 2}) _ →* H)
include h hb hbU he

/-- The representations that extend over the first compression body. -/
theorem exists_eq_comp_fst_iff : (∃ σ : FundamentalGroup (TorusSum.part b U₀ (Iic (1 / 2))) _ →* H,
      ρ = σ.comp (inclusionMap (TorusSum.part_mono b inter_subset_left
        (singleton_subset_iff.2 self_mem_Iic)) _)) ↔
    ∃ σ : FundamentalGroup U₀ ⟨y, y.2.1.1⟩ →* H, ∀ s : Fin g ⊕ Fin g,
      ρ (e (.of (s.map Fin.castSucc Fin.castSucc))) =
        σ (inclusionMap inter_subset_left _ (a s)) := by
  have hV : ∀ x, b x ∈ U₀ ∩ U₁ ↔ x.2 = 0 := fun x => by
    rw [mem_inter_iff, (hbU x).1, (hbU x).2, le_antisymm_iff]
  have hU : ∀ x, b x ∈ U₀ ↔ 0 ≤ -1 * x.2 := fun x => (hbU x).1.trans (by simp)
  have := pathConnectedSpace_surface h hb hV
  have := pathConnectedSpace_half h.exists_homeomorph_fst.choose hb (by simp) hU
  exact TorusSum.exists_eq_comp_iff_values hb hV TorusSum.isHalf_Iic hU inter_subset_left he ρ

/-- The representations that extend over the second compression body. -/
theorem exists_eq_comp_snd_iff : (∃ σ : FundamentalGroup (TorusSum.part b U₁ (Ici (1 / 2))) _ →* H,
      ρ = σ.comp (inclusionMap (TorusSum.part_mono b inter_subset_right
        (singleton_subset_iff.2 self_mem_Ici)) _)) ↔
    ∃ σ : FundamentalGroup U₁ ⟨y, y.2.1.2⟩ →* H, ∀ s : Fin g ⊕ Fin g,
      ρ (e (.of (s.map Fin.castSucc Fin.castSucc))) =
        σ (inclusionMap inter_subset_right _ (a s)) := by
  have hV : ∀ x, b x ∈ U₀ ∩ U₁ ↔ x.2 = 0 := fun x => by
    rw [mem_inter_iff, (hbU x).1, (hbU x).2, le_antisymm_iff]
  have hU : ∀ x, b x ∈ U₁ ↔ 0 ≤ 1 * x.2 := fun x => (hbU x).2.trans (by simp)
  have := pathConnectedSpace_surface h hb hV
  have := pathConnectedSpace_half h.exists_homeomorph_snd.choose hb (by simp) hU
  exact TorusSum.exists_eq_comp_iff_values hb hV TorusSum.isHalf_Ici hU inter_subset_right he ρ

end FurtherTheory.LagrangianFloer

end
