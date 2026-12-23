/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceSystem

/-!
# Homomorphisms that extend over a solid torus

A homomorphism of the fundamental group of the complement of an open solid torus comes from one of
the whole space exactly when it kills the meridian, and from one only.  So a homomorphism of a
splice that kills the common meridian of the solid tori determines homomorphisms of the two
spaces.

## Main results

* `FurtherTheory.RhoInvariant.existsUnique_extension`: the extension over a solid torus.
* `FurtherTheory.RhoInvariant.IsSplice.existsUnique_left`,
  `FurtherTheory.RhoInvariant.IsSplice.existsUnique_right`: the two homomorphisms for a splice.
-/

open Set Metric Topology AlgebraicTopology SingularSimplex FarTopology.Rho FarTopology.Rank.Linking
open TopologicalFour TopologicalFour.InfiniteRank TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- A loop of the torus is, up to homotopy, the product of its two parts. -/
theorem homotopic_torus (γ : Path (1 : Circle × Circle) 1) :
    γ.Homotopic (((γ.map continuous_fst).prod (Path.refl 1)).trans
      ((Path.refl 1).prod (γ.map continuous_snd))) := by
  rw [show ((γ.map continuous_fst).prod (Path.refl 1)).trans
    ((Path.refl 1).prod (γ.map continuous_snd)) = ((γ.map continuous_fst).trans (Path.refl 1)).prod
      ((Path.refl 1).trans (γ.map continuous_snd)) from Path.trans_prod_eq_prod_trans _ _ _ _]
  exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl (γ.map continuous_fst)).symm
    (Path.Homotopy.reflTrans (γ.map continuous_snd)).symm⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [PathConnectedSpace Y] {η : C(Circle × ℂ, Y)}
  {Γ : Type} [Group Γ]

/-- **Extension over a solid torus.**  A homomorphism of the fundamental group of the complement
of a solid torus that kills the meridian comes from exactly one of the whole space. -/
theorem existsUnique_extension (hη : IsOpenEmbedding η)
    (ψ : FundamentalGroup (Outside η) (rim hη 1) →* Γ)
    (hψ : ∀ γ : Path (1 : Circle) 1, ψ (FundamentalGroup.fromPath
      ⟦((Path.refl (1 : Circle)).prod γ).map (rim hη).continuous⟧) = 1) :
    ∃! φ : FundamentalGroup Y (outsideIncl η (rim hη 1)) →* Γ,
      ψ = φ.comp (FundamentalGroup.map (outsideIncl η) (rim hη 1)) := by
  have := pathConnectedSpace_outside hη
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨c, hc⟩ := exists_collapse_outside hη
  have hi : (outsideIncl η).comp (rim hη) = (solid η).comp solidRim := rfl
  have hmeet : range (outsideIncl η) ∩ range (solid η) ⊆ range ((outsideIncl η).comp (rim hη)) := by
    rintro _ ⟨⟨x, rfl⟩, p, hp⟩
    have h1 : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
      (not_lt.1 fun hlt => x.2 ⟨(p.1, p.2), hlt, hp⟩)
    exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), hp⟩
  have hu : range (outsideIncl η) ∪ range (solid η) = univ := by
    rw [show range (outsideIncl η) = (η '' {u | ‖u.2‖ < 1})ᶜ from Subtype.range_coe, range_solid]
    exact (torusSeam hη).union
  refine existsUnique_of_exists_of_unique ?_ fun φ φ' h h' => ?_
  · obtain ⟨b, hb, hbψ⟩ := Twisted.exists_cocycle_of_hom (rim hη 1) ψ
    let k : C(Circle × closedBall (0 : ℂ) 1, Outside η) :=
      (rim hη).comp ⟨fun p => (p.1, 1), by fun_prop⟩
    have hb' := isGroupCocycle_of_isCocycle hb
    obtain ⟨a, -, ha, haV, -⟩ := exists_glued_system (iV := rim hη) (iW := solidRim)
      IsEmbedding.subtypeVal (isEmbedding_solid hη) c hc (isEmbedding_rim hη) hi hmeet hb'
      (isGroupCocycle_pullCochain hb' k) 1 fun γ => by
        have h1 := (hbψ (((Path.refl (1 : Circle)).prod (γ.map continuous_snd)).map
          (rim hη).continuous)).trans (by rw [hψ, inv_one])
        rw [pullCochain_pullCochain, pullCochain_ofPath, pullCochain_ofPath,
          hb.ofPath_eq_of_homotopic ((homotopic_torus γ).map (rim hη)), Path.map_trans,
          hb.ofPath_trans]
        exact (congrArg (b _ * ·) h1).trans (mul_one _)
    refine ⟨cocycleHom ha _, MonoidHom.ext fun p => ?_⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have h1 : a (ofPath (γ.map (outsideIncl η).continuous)) = b (ofPath γ) :=
      (pullCochain_ofPath (outsideIncl η) a γ).symm.trans (congrFun haV _)
    exact ((congrArg Inv.inv (h1.trans (hbψ γ))).trans (inv_inv _)).symm
  · obtain ⟨b, hb, hbφ⟩ := Twisted.exists_cocycle_of_hom (outsideIncl η (rim hη 1)) φ
    obtain ⟨b', hb', hbφ'⟩ := Twisted.exists_cocycle_of_hom (outsideIncl η (rim hη 1)) φ'
    have hl : ∀ γ : Path (rim hη 1) (rim hη 1),
        b' (ofPath (γ.map (outsideIncl η).continuous)) =
          b (ofPath (γ.map (outsideIncl η).continuous)) := fun γ => by
      rw [hbφ, hbφ']
      exact congrArg Inv.inv (DFunLike.congr_fun (h'.symm.trans h) (FundamentalGroup.fromPath ⟦γ⟧))
    have key := eq_on_loops_of_pieces (eV := outsideIncl η) (eW := solid η) (iV := rim hη)
      (iW := solidRim) IsEmbedding.subtypeVal (isEmbedding_solid hη) c hc hi hu hmeet
      (isGroupCocycle_of_isCocycle hb) (isGroupCocycle_of_isCocycle hb') 1 (fun γ => by
        rw [pullCochain_ofPath, pullCochain_ofPath]
        exact hl γ) fun γ => by
        obtain ⟨δ, hδ⟩ := exists_homotopic_solidRim γ
        rw [pullCochain_ofPath, pullCochain_ofPath, hb.ofPath_eq_of_homotopic (hδ.map (solid η)),
          hb'.ofPath_eq_of_homotopic (hδ.map (solid η))]
        exact hl (δ.map (rim hη).continuous)
    refine MonoidHom.ext fun p => ?_
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact inv_injective ((hbφ γ).symm.trans ((key γ).symm.trans (hbφ' γ)))

variable {M N L : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)}
  (h : IsSplice η ν f g)
  {φL : FundamentalGroup L (f (rim h.left 1)) →* Γ}
  (hφ : ∀ γ : Path (1 : Circle) 1, φL (FundamentalGroup.fromPath
    ⟦((Path.refl (1 : Circle)).prod γ).map (f.comp (rim h.left)).continuous⟧) = 1)
include hφ

/-- **The homomorphism of the first 3-manifold** that agrees with one of the splice, if this kills
the common meridian of the solid tori. -/
theorem IsSplice.existsUnique_left [T2Space M] [PathConnectedSpace M] :
    ∃! φM : FundamentalGroup M (outsideIncl η (rim h.left 1)) →* Γ,
      φL.comp (FundamentalGroup.map f (rim h.left 1)) =
        φM.comp (FundamentalGroup.map (outsideIncl η) (rim h.left 1)) :=
  existsUnique_extension h.left _ hφ

/-- **The homomorphism of the second 3-manifold.** -/
theorem IsSplice.existsUnique_right [T2Space N] [PathConnectedSpace N] :
    ∃! φN : FundamentalGroup N (outsideIncl ν (rim h.right 1)) →* Γ,
      φL.comp (FundamentalGroup.mapOfEq g (DFunLike.congr_fun h.comp_rim 1).symm) =
        φN.comp (FundamentalGroup.map (outsideIncl ν) (rim h.right 1)) :=
  existsUnique_extension h.right _ fun γ => by
    rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
    refine Eq.trans (congrArg (fun q => φL (FundamentalGroup.fromPath ⟦q⟧)) ?_) (hφ γ)
    exact Path.ext (funext fun t => (DFunLike.congr_fun h.comp_rim (1, γ t)).symm)

end FurtherTheory.RhoInvariant

end
