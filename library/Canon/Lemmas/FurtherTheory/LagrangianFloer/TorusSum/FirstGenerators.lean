/-
Representations of the connected sum at the generators of the surface.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Factoring
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Generation

/-!
# The values at the generators of the surface

A homomorphism from the group of `Σ# ∖ {w}` extends over a compression body without the line over `w`
exactly when its values at the generators which come from `Σ` are those of a homomorphism from the group
of the handlebody.
-/

open Set Topology FundamentalGroup
open FarTopology.SkeinFloer (inclusionMap)

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U V : Set Y} {J : Set ℝ} {ε : ℝ}

/-- The fundamental group of `Σ# ∖ {w}` at any base point on `Σ ∖ {z}`. -/
theorem existsUnique_monoidHom_of_path (hb : IsOpenEmbedding b) (hV : Fits b V {1 / 2})
    [PathConnectedSpace ↥(V \ {b 0})] {y : ↥(V \ {b 0})} (q : Path (nearBall hb hV rfl) y)
    {H : Type*} [Group H] (f : FundamentalGroup _ y →* H) (x x' : H) :
    ∃! k : FundamentalGroup _ (inclusion b V {1 / 2} y) →* H,
      k.comp (FundamentalGroup.map (inclusion b V {1 / 2}) y) = f ∧
        k (fundamentalGroupMulEquivOfPath (q.map (inclusion b V {1 / 2}).continuous)
          (gridClass hb hV rfl (fromPath (.mk rowLoop)))) = x ∧
        k (fundamentalGroupMulEquivOfPath (q.map (inclusion b V {1 / 2}).continuous)
          (gridClass hb hV rfl (fromPath (.mk columnLoop)))) = x' := by
  let T := fundamentalGroupMulEquivOfPath (q.map (inclusion b V {1 / 2}).continuous)
  obtain ⟨k, ⟨h1, h2, h3⟩, h4⟩ := existsUnique_monoidHom_surface hb hV
    (f.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom) x x'
  have hT : ∀ k : FundamentalGroup _ (inclusion b V {1 / 2} y) →* H,
      k.comp (FundamentalGroup.map (inclusion b V {1 / 2}) y) = f ↔
      (k.comp T.toMonoidHom).comp (FundamentalGroup.map (inclusion b V {1 / 2}) _) =
        f.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom := fun k => by
    have h : ∀ p, T (FundamentalGroup.map (inclusion b V {1 / 2}) _ p) =
        FundamentalGroup.map (inclusion b V {1 / 2}) y (fundamentalGroupMulEquivOfPath q p) := fun p =>
      (map_fundamentalGroupMulEquivOfPath _ q p).symm
    constructor <;> intro hk <;> refine MonoidHom.ext fun p => ?_
    · exact (congrArg k (h p)).trans (DFunLike.congr_fun hk _)
    · obtain ⟨p, rfl⟩ := (fundamentalGroupMulEquivOfPath q).surjective p
      exact (congrArg k (h p)).symm.trans (DFunLike.congr_fun hk p)
  refine ⟨k.comp T.symm.toMonoidHom, ⟨(hT _).2 ?_, ?_, ?_⟩, fun k' hk' => ?_⟩
  · rw [← h1]
    exact MonoidHom.ext fun p => congrArg k (T.symm_apply_apply _)
  · exact (congrArg k (T.symm_apply_apply _)).trans h2
  · exact (congrArg k (T.symm_apply_apply _)).trans h3
  · rw [← h4 (k'.comp T.toMonoidHom) ⟨(hT _).1 hk'.1, hk'.2⟩]
    exact MonoidHom.ext fun p => congrArg k' (T.apply_symm_apply p).symm

/-- The generators which come from `Σ` generate the fundamental group of `Σ ∖ {z}`. -/
theorem surjective_lift (hb : IsOpenEmbedding b) (hV : Fits b V {1 / 2}) [PathConnectedSpace ↥(V \ {b 0})]
    {y : ↥(V \ {b 0})} {g : ℕ} (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (part b V {1 / 2}) (inclusion b V {1 / 2} y))
    {c : Fin g ⊕ Fin g → FundamentalGroup _ y} (hc : ∀ s, FundamentalGroup.map (inclusion b V {1 / 2}) y
      (c s) = e (.of (s.map Fin.castSucc Fin.castSucc))) : Function.Surjective (FreeGroup.lift c) := by
  let q := PathConnectedSpace.somePath (nearBall hb hV rfl) y
  obtain ⟨k, ⟨hk, -⟩, -⟩ := existsUnique_monoidHom_of_path hb hV q (.id _) 1 1
  exact FreeGroup.surjective_lift_of_freeFactor e
    (Function.LeftInverse.injective (g := k) fun p => DFunLike.congr_fun hk p)
    (fun m f x x' => existsUnique_monoidHom_of_path hb hV q f x x') hc

/-- **The representations that extend over a compression body**, in terms of the values at the
generators which come from `Σ`. -/
theorem exists_eq_comp_iff_values (hb : IsOpenEmbedding b) (hV : ∀ x, b x ∈ V ↔ x.2 = 0)
    (hJ : IsHalf ε J) (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) (hVU : V ⊆ U) [PathConnectedSpace ↥(V \ {b 0})]
    [PathConnectedSpace ↥(U \ {b 0})] {y : ↥(V \ {b 0})} {g : ℕ}
    {a : Fin g ⊕ Fin g → FundamentalGroup V ⟨y, y.2.1⟩}
    {e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (part b V {1 / 2}) (inclusion b V {1 / 2} y)}
    (h : ∀ s, ∃ c : FundamentalGroup _ y, inclusionMap sdiff_subset y c = a s ∧
      FundamentalGroup.map (inclusion b V {1 / 2}) y c = e (.of (s.map Fin.castSucc Fin.castSucc)))
    {H : Type*} [Group H] (ρ : FundamentalGroup _ (inclusion b V {1 / 2} y) →* H) :
    (∃ σ : FundamentalGroup (part b U J) _ →* H, ρ = σ.comp
      (inclusionMap (part_mono b hVU (singleton_subset_iff.2 hJ.half_mem)) _)) ↔
    ∃ σ : FundamentalGroup U _ →* H, ∀ s : Fin g ⊕ Fin g,
      ρ (e (.of (s.map Fin.castSucc Fin.castSucc))) = σ (inclusionMap hVU _ (a s)) := by
  rw [exists_eq_comp_iff hb hV hJ hU hVU]
  choose c hc hc' using h
  have hcomp : ∀ p, inclusionMap (sdiff_subset.trans hVU) y p =
      inclusionMap hVU _ (inclusionMap sdiff_subset y p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  refine exists_congr fun σ => ⟨fun hσ s => ?_, fun hσ => ?_⟩
  · rw [← hc', ← hc, ← hcomp]
    exact DFunLike.congr_fun hσ _
  · refine (MonoidHom.cancel_right (surjective_lift hb (fits_surface hV) e hc')).1
      (FreeGroup.ext_hom _ _ fun s => ?_)
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rw [hc', hσ, hcomp, hc]

end FurtherTheory.LagrangianFloer.TorusSum

end
