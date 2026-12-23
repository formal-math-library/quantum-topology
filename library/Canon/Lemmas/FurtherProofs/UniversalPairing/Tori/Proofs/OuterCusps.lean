/-
The edges at an outer vertex are the free abelian subgroups of rank two.
-/
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.LeastCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.CuspVertices

/-!
# Outer vertices are cusp vertices

In an atoroidal manifold with incompressible boundary every free abelian subgroup of rank two fixes
a lifted boundary torus: it lies in the group of a boundary component, and among the closed surfaces
only the torus has such subgroups.  So at an outer vertex of the tree of a least cut along tori the
groups of the edges are the free abelian subgroups of rank two, up to inclusion.

## Main results

* `UniversalPairing.mem_torusBoundary_of_injective`: boundary components with such a subgroup.
* `UniversalPairing.exists_le_stabilizer_of_isAtoroidal`: atoroidal manifolds.
* `UniversalPairing.IsLeastCut.isCuspVertex`: outer vertices.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open Manifold3 (IsAtoroidal)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

section Atoroidal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (hX : Canon.IsOrientableManifold 3 X)
include hX

/-- A boundary component whose group has a free abelian subgroup of rank two is a torus. -/
theorem mem_torusBoundary_of_injective (z : manifoldBoundary 3 X)
    {φ : Multiplicative (ℤ × ℤ) →* FundamentalGroup (manifoldBoundary 3 X) z} (hφ : Injective φ) :
    (z : X) ∈ torusBoundary X := by
  have hGc := hX.isClosedTopologicalManifold_boundaryComponent z
  have hGor := hX.isOrientableManifold_boundaryComponent z
  have := hGc.compactSpace
  have : ConnectedSpace (connectedComponent z) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let z' : connectedComponent z := ⟨z, mem_connectedComponent⟩
  have := hX.1.t2Space
  have := hX.1.secondCountable
  have := (hX.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  let e : FundamentalGroup (connectedComponent z) z' ≃*
      FundamentalGroup (manifoldBoundary 3 X) z := MulEquiv.ofBijective _
    (Canon.bijective_map_val_of_connectedComponent_subset (x := z) z'.2 subset_rfl)
  have hφ' : Injective (e.symm.toMonoidHom.comp φ) := e.symm.injective.comp hφ
  have : Nontrivial (FundamentalGroup (connectedComponent z) z') := hφ'.nontrivial
  obtain ⟨τ⟩ := TorusTheorem.nonempty_homeomorph_torus_of_commute hGor hGc.interior_eq_univ
    (x := z') fun a b => by
      by_contra hab
      exact TorusTheorem.not_exists_injective_hom_of_not_commute hGor hGc.interior_eq_univ
        ⟨a, b, hab⟩ ⟨_, hφ'⟩
  exact ⟨z.2, ⟨((Homeomorph.setCongr (connectedComponentIn_eq_image z.2)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans τ⟩⟩

omit [CompactSpace X] hX in
/-- A lifted boundary torus has the stabiliser of the lifted boundary component. -/
theorem stabilizer_of_torusBoundary {x z : X} (hz : z ∈ torusBoundary X)
    (p : Path.Homotopic.Quotient x z) : stabilizer (FundamentalGroup X x) (Piece.of hz p) =
      stabilizer (FundamentalGroup X x) (Piece.of hz.1 p) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Piece.smul_of, Piece.smul_of, Piece.of_eq_of_iff,
    Piece.of_eq_of_iff]
  refine exists_congr fun η => and_congr_left fun _ => ⟨fun h t => (h t).1, fun h t => ?_⟩
  exact subset_torusBoundary (isPreconnected_range η.continuous) (range_subset_iff.2 h)
    ⟨z, ⟨0, η.source⟩, hz⟩ ⟨t, rfl⟩

/-- **In an atoroidal manifold with incompressible boundary every free abelian subgroup of rank two
fixes a lifted boundary torus.** -/
theorem exists_le_stabilizer_of_isAtoroidal (hat : IsAtoroidal X)
    (hinj : Canon.IsPi1Injective (manifoldBoundary 3 X)) {x : X}
    {H : Subgroup (FundamentalGroup X x)} (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ w : Piece x (torusBoundary X), H ≤ stabilizer (FundamentalGroup X x) w := by
  have hbd : TopManifold.boundary 3 X = manifoldBoundary 3 X :=
    (TopManifold.IsTopologicalManifold.ofOther hX.1).boundary_eq_other
  obtain ⟨C, hC, K, hK, hHK⟩ := Manifold3.exists_peripheral_of_isAtoroidal hat x H hH
  rw [FundamentalGroup.peripheralStructureB, hbd] at hC
  obtain ⟨z, γ, rfl⟩ := hC
  obtain ⟨g, rfl⟩ := hK
  obtain ⟨e⟩ := hH
  let Φ : FundamentalGroup (manifoldBoundary 3 X) z →* FundamentalGroup X x :=
    (MulAut.conj g).toMonoidHom.comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ z))
  have hΦ : Injective Φ := (MulAut.conj g).injective.comp
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).injective.comp (hinj z))
  have hr : H ≤ Φ.range := by
    rwa [MonoidHom.range_comp, MonoidHom.range_comp]
  have hz : (z : X) ∈ torusBoundary X := mem_torusBoundary_of_injective hX z
    (φ := (MonoidHom.ofInjective hΦ).symm.toMonoidHom.comp
      ((Subgroup.inclusion hr).comp e.symm.toMonoidHom))
    ((MonoidHom.ofInjective hΦ).symm.injective.comp
      ((Subgroup.inclusion_injective hr).comp e.symm.injective))
  refine ⟨g • Piece.of hz (qmk γ.symm), hHK.trans (le_of_eq ?_)⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_of_torusBoundary,
    stabilizer_eq_peripheral, Path.symm_symm]

end Atoroidal

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  {C : TwoSidedCut M} {x₀ x : M}

/-- **The edges at an outer vertex** are the free abelian subgroups of rank two of its group, up to
inclusion, and different edges have no common element. -/
theorem IsLeastCut.isCuspVertex (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    (hne : (manifoldBoundary 3 M).Nonempty) [Infinite (FundamentalGroup M x₀)]
    (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (hout : ¬ piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M) :
    IsCuspVertex (FundamentalGroup M x₀)
      (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
      (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) := by
  have hint := h.range_subset_interior
  have hP := h.isTorusPiece hM hirr hinj hne hx
  have := hP.compactSpace
  have hT := h.isTorusTree hM hirr hinj x₀
  obtain ⟨f, hadj, hf, hsurj, hsmul⟩ := exists_torusTree_planes hP hint hx γ
  have ⟨_, h𝒯, _, hC⟩ := h
  let e := (MonoidHom.ofInjective (hP.pieceHom_injective hx γ)).trans (MulEquiv.subgroupCongr
    (range_pieceHom_inl (B := torusBoundary M) hx γ))
  refine ⟨hT.nonempty_subgroupOf, fun H ⟨k⟩ => ?_, fun {a b g} ha hb hg hgv hga hgb => ?_⟩
  · have hat := hP.seifertFibration_or_isAtoroidal.resolve_left
      fun ⟨S⟩ => hout (hP.subset_torusBoundary h𝒯 hC hint hx S)
    have hw := exists_le_stabilizer_of_isAtoroidal hP.isOrientableManifold hat
      hP.isPi1Injective_boundary (H := H.map e.symm.toMonoidHom)
      ⟨(e.symm.subgroupMap H).symm.trans k⟩
    rw [hP.torusBoundary_eq h𝒯 hC hint hx] at hw
    obtain ⟨w, hw⟩ := hw
    refine ⟨f w, hadj w, fun g hg => ?_⟩
    have h1 : e.symm g • w = w := hw ⟨g, hg, rfl⟩
    have h2 : pieceHom hx γ (e.symm g) = g := congrArg Subtype.val (e.apply_symm_apply g)
    rw [← h2, ← hsmul, h1]
  · obtain ⟨w, rfl⟩ := hsurj a ha
    obtain ⟨w', rfl⟩ := hsurj b hb
    have h2 : pieceHom hx γ (e.symm ⟨g, hgv⟩) = g := congrArg Subtype.val (e.apply_symm_apply _)
    by_contra hww
    rw [← h2, ← hsmul] at hga hgb
    refine hg ?_
    rw [← h2, (hP.isCuspedRetract h𝒯 hC hint hx hout).1.eq_one (ne_of_apply_ne f hww) _ (hf hga)
      (hf hgb), map_one]

end UniversalPairing
