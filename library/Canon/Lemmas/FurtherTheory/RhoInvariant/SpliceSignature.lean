/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.Independence
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceFilling
import Canon.Lemmas.Manifold3.LinkTubeExterior

/-!
# The signature of the 4-manifold bounded by a splice

The twisted signature of the 4-manifold bounded by a splice is the sum of those of its two pieces,
if the circle of the solid torus gives the first homology of one of the 3-manifolds and of the
complement of the solid torus in it.

## Main results

* `FurtherTheory.RhoInvariant.SpliceFilling.signature_eq_add`: additivity of the signature.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology FarTopology.Rho GroupRing
open TopManifold TopManifold.IsRhoInvariant TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {M N L V W X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X] {η : C(Circle × ℂ, M)}
  {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)} {iM : C(M, V)} {iN : C(N, W)}

/-- The complement of an open solid torus in a closed 3-manifold is a manifold. -/
theorem isTopologicalManifold_outside [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (hν : IsOpenEmbedding ν) :
    IsTopologicalManifold 3 (Outside ν) := by
  have hs : IsOpenEmbedding (Prod.snd : Fin 1 × (Circle × ℂ) → Circle × ℂ) :=
    .of_continuous_injective_isOpenMap continuous_snd
      (fun p q h => Prod.ext (Subsingleton.elim _ _) h) isOpenMap_snd
  have h := Manifold3.LinkTube.isTopologicalManifold_compl_tubes (hν.comp hs)
  have e : (ν ∘ Prod.snd : Fin 1 × (Circle × ℂ) → N) '' {p | ‖p.2.2‖ < 1} =
      ν '' {u | ‖u.2‖ < 1} := by
    rw [image_comp]
    congr 1
    ext u
    exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun hu => ⟨(0, u), hu, rfl⟩⟩
  rwa [e] at h

/-- A 3-manifold meets the image of the splice off the open solid torus. -/
theorem preimage_range_eq (h : IsSplice η ν f g) {m : C(M, X)} {n : C(N, X)} {iL : C(L, X)}
    (hm : Function.Injective m) (hn : Function.Injective n)
    (hf : iL.comp f = m.comp (outsideIncl η)) (hg : iL.comp g = n.comp (outsideIncl ν))
    (hi : m.comp (solid η) = n.comp (solid ν)) :
    m ⁻¹' range iL = (η '' {u | ‖u.2‖ < 1})ᶜ := by
  ext x
  refine ⟨?_, fun hx => ⟨f ⟨x, hx⟩, DFunLike.congr_fun hf ⟨x, hx⟩⟩⟩
  rintro ⟨l, hl⟩ ⟨u, hu, rfl⟩
  rcases h.cover.symm.subset (mem_univ l) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact y.2 ⟨u, hu, hm (hl.symm.trans (DFunLike.congr_fun hf y))⟩
  · have h1 := DFunLike.congr_fun hi (u.1, ⟨u.2, mem_closedBall_zero_iff.2 (le_of_lt hu)⟩)
    exact y.2 ⟨u, hu, hn (h1.symm.trans (hl.symm.trans (DFunLike.congr_fun hg y)))⟩

/-- **Additivity of the signature.**  The signature of the 4-manifold bounded by a splice is the
sum of those of the two pieces, if a curve gives the first homology of the second 3-manifold and
of the complement of its solid torus. -/
theorem SpliceFilling.signature_eq_add [T2Space M] [T2Space N] [CompactSpace N]
    [PathConnectedSpace N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (G : SpliceFilling iM iN f g X) (h : IsSplice η ν f g) (hiM : IsEmbedding iM)
    (hiN : IsEmbedding iN) (c : C(Circle, Outside ν))
    (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
    (hic : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ((outsideIncl ν).comp c))))
    {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain X Γ 1}
    (ha : IsGroupCocycle a) {zM : singularChain M 3} {o : Manifold.Orientation (𝓡 3) N}
    {zN : singularChain N 3} (hzN : Manifold.IsFundamentalCycle o zN) {zV : singularChain V 4}
    {zW : singularChain W 4} (hzV : singularChainBoundary V 4 zV = singularChainPush 3 iM zM)
    (hzW : singularChainBoundary W 4 zW = singularChainPush 3 iN zN)
    (hR : singularChainBoundary X 4 (G.chain zV zW) ∈ singularChainsIn X (boundary 4 X) 3)
    {sV sW s : ℝ}
    (hV : HasPairingSignature (cocyclePairing (pullCochain G.eV a) zV (range iM)) sV)
    (hW : HasPairingSignature (cocyclePairing (pullCochain G.eW a) zW (range iN)) sW)
    (hX : HasPairingSignature (cocyclePairing a (G.chain zV zW) (boundary 4 X)) s) :
    s = sV + sW := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hm : IsEmbedding (G.eV.comp iM) := G.isEmbedding_eV.comp hiM
  have hn : IsEmbedding (G.eW.comp iN) := G.isEmbedding_eW.comp hiN
  refine G.toCornerGluing.signature_eq_add (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) ha hiM
    hiN hzV hzW hR (fun y hy hyN => exists_coboundary_of_splice hm hn h.left h.right G.comp_solid
      ?_ ?_ ?_ hΓ ha (Rho.isSeamNondegenerate_of_isFundamentalCycle hΓ hzN _
        (isGroupCocycle_pullCochain ha _)) (isTopologicalManifold_outside h.right) c hc hic hy hyN)
    hV hW hX
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    exact G.inter_subset ⟨⟨iM x, rfl⟩, iN y, hy⟩
  · exact (congrArg (G.eV.comp iM ⁻¹' ·) G.range_eq).symm.trans
      (preimage_range_eq h hm.injective hn.injective G.comp_left G.comp_right G.comp_solid)
  · exact (congrArg (G.eW.comp iN ⁻¹' ·) G.range_eq).symm.trans
      (preimage_range_eq h.symm hn.injective hm.injective G.comp_right G.comp_left
        G.comp_solid.symm)

end FurtherTheory.RhoInvariant

end
