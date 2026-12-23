/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceFilling

/-!
# The coefficient system of a splice

Homomorphisms of the fundamental groups of `M`, `N` and their splice agree on the loops off the
solid tori.  If those of `M` and `N` extend over the 4-manifolds they bound, that of the splice
extends over the glued 4-manifold, with the given restrictions.

## Main results

* `FurtherTheory.RhoInvariant.SpliceFilling.exists_system`: the extension.
-/

open CategoryTheory Simplicial Opposite Set Metric Topology AlgebraicTopology SingularSimplex
open FarTopology.Rho TopologicalFour TopologicalFour.InfiniteRank
open TopManifold TopManifold.IsRhoInvariant TopManifold.IsEquivariantL2Signature

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- A loop in the solid torus can be moved to its torus. -/
theorem exists_homotopic_solidRim (γ : Path (solidRim 1) (solidRim 1)) :
    ∃ δ : Path (1 : Circle × Circle) 1, γ.Homotopic (δ.map solidRim.continuous) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let γ₁ : Path (1 : Circle) 1 := γ.map continuous_fst
  let γ₂ : Path (solidRim 1).2 (solidRim 1).2 := γ.map continuous_snd
  refine ⟨γ₁.prod (Path.refl 1), ?_⟩
  obtain ⟨H⟩ : γ₂.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  exact ⟨Path.Homotopic.prodHomotopy (.refl γ₁) H⟩

variable {M N L V W X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X] {η : C(Circle × ℂ, M)}
  {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)} {iM : C(M, V)} {iN : C(N, W)}
  {Γ : Type} [Group Γ]

omit [Group Γ] in
/-- The value of a restricted system on a path. -/
theorem pullCochain_ofPath {Y : Type} [TopologicalSpace Y] (i : C(Y, X)) (a : singularCochain X Γ 1)
    {y y' : Y} (γ : Path y y') : pullCochain i a (ofPath γ) = a (ofPath (γ.map i.continuous)) :=
  congrArg a (toSSet_map_ofPath i γ)

variable (h : IsSplice η ν f g) {φL : FundamentalGroup L (f (rim h.left 1)) →* Γ}
  {φM : FundamentalGroup M (outsideIncl η (rim h.left 1)) →* Γ}
  {φN : FundamentalGroup N (outsideIncl ν (rim h.right 1)) →* Γ}
  (hφM : φL.comp (FundamentalGroup.map f (rim h.left 1)) =
    φM.comp (FundamentalGroup.map (outsideIncl η) (rim h.left 1)))
  (hφN : φL.comp (FundamentalGroup.mapOfEq g (DFunLike.congr_fun h.comp_rim 1).symm) =
    φN.comp (FundamentalGroup.map (outsideIncl ν) (rim h.right 1)))

include hφM in
/-- The homomorphisms of the splice and of the first 3-manifold agree on the loops off the solid
torus. -/
theorem apply_left (γ : Path (rim h.left 1) (rim h.left 1)) :
    φL (FundamentalGroup.fromPath ⟦γ.map f.continuous⟧) =
      φM (FundamentalGroup.fromPath ⟦γ.map (outsideIncl η).continuous⟧) :=
  DFunLike.congr_fun hφM (FundamentalGroup.fromPath ⟦γ⟧)

include hφN in
/-- The same for the second one. -/
theorem apply_right (γ : Path (rim h.right 1) (rim h.right 1)) :
    φL (FundamentalGroup.fromPath ⟦(γ.map g.continuous).cast (DFunLike.congr_fun h.comp_rim 1)
      (DFunLike.congr_fun h.comp_rim 1)⟧) =
      φN (FundamentalGroup.fromPath ⟦γ.map (outsideIncl ν).continuous⟧) := by
  have h1 := DFunLike.congr_fun hφN (FundamentalGroup.fromPath ⟦γ⟧)
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply] at h1
  exact h1

include hφM hφN in
/-- The homomorphisms of the two 3-manifolds agree on the loops of the solid torus. -/
theorem apply_solid (γ : Path (solidRim 1) (solidRim 1)) :
    φM (FundamentalGroup.fromPath ⟦γ.map (solid η).continuous⟧) =
      φN (FundamentalGroup.fromPath ⟦γ.map (solid ν).continuous⟧) := by
  obtain ⟨δ, hδ⟩ := exists_homotopic_solidRim γ
  have h1 := apply_left h hφM (δ.map (rim h.left).continuous)
  have h2 := apply_right h hφN (δ.map (rim h.right).continuous)
  have h3 : (⟦γ.map (solid η).continuous⟧ : Path.Homotopic.Quotient _ _) =
      ⟦(δ.map (rim h.left).continuous).map (outsideIncl η).continuous⟧ :=
    Quotient.sound (hδ.map (solid η))
  have h4 : (⟦γ.map (solid ν).continuous⟧ : Path.Homotopic.Quotient _ _) =
      ⟦(δ.map (rim h.right).continuous).map (outsideIncl ν).continuous⟧ :=
    Quotient.sound (hδ.map (solid ν))
  have h5 : (δ.map (rim h.left).continuous).map f.continuous =
      ((δ.map (rim h.right).continuous).map g.continuous).cast (DFunLike.congr_fun h.comp_rim 1)
        (DFunLike.congr_fun h.comp_rim 1) :=
    Path.ext (funext fun t => DFunLike.congr_fun h.comp_rim (δ t))
  exact (congrArg (fun q => φM (FundamentalGroup.fromPath q)) h3).trans (h1.symm.trans
    ((congrArg (fun q => φL (FundamentalGroup.fromPath ⟦q⟧)) h5).trans (h2.trans
      (congrArg (fun q => φN (FundamentalGroup.fromPath q)) h4).symm)))

include hφM hφN in
/-- **The coefficient system of a splice.**  Coefficient systems on the two 4-manifolds that
induce the homomorphisms of the two 3-manifolds come from one that induces that of the splice. -/
theorem SpliceFilling.exists_system [T2Space M] [T2Space N] [PathConnectedSpace M]
    [PathConnectedSpace N] [PathConnectedSpace L] (G : SpliceFilling iM iN f g X)
    (hiM : IsEmbedding iM) {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1}
    (haV : IsGroupCocycle aV) (haW : IsGroupCocycle aW)
    (hV : InducesHom (pullCochain iM aV) (outsideIncl η (rim h.left 1)) φM)
    (hW : InducesHom (pullCochain iN aW) (outsideIncl ν (rim h.right 1)) φN) :
    ∃ (a : singularCochain X Γ 1) (u : W → Γ), IsGroupCocycle a ∧ pullCochain G.eV a = aV ∧
      pullCochain G.eW a = Twisted.gauge u aW ∧
        InducesHom (pullCochain G.iL a) (f (rim h.left 1)) φL := by
  have := pathConnectedSpace_outside h.left
  have := pathConnectedSpace_outside h.right
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨a, u, ha, hV', hW', hu⟩ := exists_glued_system (iV := iM.comp (solid η))
    (iW := iN.comp (solid ν)) G.isEmbedding_eV G.isEmbedding_eW G.collapseV G.keep
    (hiM.comp (isEmbedding_solid h.left)) G.comp_solid G.inter_subset haV haW (solidRim 1)
    fun γ => by
      rw [← pullCochain_pullCochain, ← pullCochain_pullCochain, pullCochain_ofPath,
        pullCochain_ofPath, ← pathSimplex_eq_ofPath, ← pathSimplex_eq_ofPath]
      exact (hV _).trans ((congrArg _ (apply_solid h hφM hφN γ)).trans (hW _).symm)
  obtain ⟨aL, haL, hL⟩ := Twisted.exists_cocycle_of_hom (f (rim h.left 1)) φL
  obtain ⟨c, hc⟩ := h.exists_collapse
  have hl : pullCochain f (pullCochain G.iL a) =
      pullCochain (outsideIncl η) (pullCochain iM aV) := by
    rw [← hV', pullCochain_pullCochain, G.comp_left]
    rfl
  have hr : pullCochain g (pullCochain G.iL a) =
      pullCochain (outsideIncl ν) (pullCochain iN (Twisted.gauge u aW)) := by
    rw [← hW', pullCochain_pullCochain, G.comp_right]
    rfl
  refine ⟨a, u, ha, hV', hW', fun γ => ?_⟩
  rw [pathSimplex_eq_ofPath]
  refine (eq_on_loops_of_pieces h.isClosedEmbedding_left.isEmbedding
    h.isClosedEmbedding_right.isEmbedding c hc h.comp_rim h.cover h.inter_subset
    (isGroupCocycle_of_isCocycle haL) (isGroupCocycle_pullCochain ha G.iL) 1 (fun γ => ?_)
    (fun γ => ?_) γ).trans (hL γ)
  · rw [hl, pullCochain_ofPath, pullCochain_ofPath, ← pathSimplex_eq_ofPath]
    exact (hV _).trans ((congrArg _ (apply_left h hφM γ)).symm.trans (hL _).symm)
  · have h1 : ∀ δ : Path (outsideIncl ν (rim h.right 1)) (outsideIncl ν (rim h.right 1)),
        pullCochain iN (Twisted.gauge u aW) (ofPath δ) = pullCochain iN aW (ofPath δ) := fun δ => by
      have hu' : u (iN (outsideIncl ν (rim h.right 1))) = 1 := hu
      rw [pullCochain_ofPath, pullCochain_ofPath]
      simp [Twisted.gauge, toMap_ofPath, hu']
    rw [hr, pullCochain_ofPath, h1, ← pathSimplex_eq_ofPath, pullCochain_ofPath]
    exact (hW _).trans ((congrArg _ (apply_right h hφN γ)).symm.trans (hL _).symm)

end FurtherTheory.RhoInvariant

end
