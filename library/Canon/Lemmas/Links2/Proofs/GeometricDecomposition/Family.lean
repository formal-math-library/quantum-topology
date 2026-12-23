import Canon.Manifold3.GeometricDecomposition
import Canon.Manifold3.GeometricDecomposition.Proofs.Assembly

/-!
# Geometric families of tori and geometric decompositions

`Manifold3.GeometricDecompositionReduction.IsGeometricFamily` asks the components of the complement
of the tori to be Seifert fibred or to have a complete hyperbolic structure, of any volume. The
official `Manifold3.IsGeometricDecomposition` asks for finite volume, except in a compact manifold
with a boundary component that is not a torus.

## Main results

* `Published2.Links.GeometricDecomposition.isGeometricDecomposition_iff`: the difference between
  the two notions, in every space.
* `Published2.Links.GeometricDecomposition.isGeometricFamily_iff`: they agree in compact orientable
  irreducible 3-manifolds.
-/

open Set Topology NormalSurfaces
open scoped Manifold ContDiff

namespace Published2.Links.GeometricDecomposition

open Manifold3 Manifold3.GeometricDecompositionReduction

universe u

section Space

variable {M : Type*} [TopologicalSpace M] {𝒯 : Set (Set M)}

/-- In every space the geometric decompositions are the geometric families in which the components
without a Seifert fibration have finite volume, this last condition being void in a compact manifold
with a boundary component that is not a torus. -/
theorem isGeometricDecomposition_iff :
    IsGeometricDecomposition 𝒯 ↔ IsGeometricFamily 𝒯 ∧
      (CompactSpace M ∧ ¬ HasToralBoundary M ∨ HasFiniteVolumeOff (⋃₀ 𝒯)) := by
  have hb : (∃ y ∈ TopManifold.boundary 3 M,
      IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) ↔
        ¬ HasToralBoundary M := by
    simp [HasToralBoundary]
  rw [IsGeometricDecomposition, hb]
  constructor
  · rintro ⟨hfin, hd, htori, hgeo⟩
    refine ⟨⟨hfin, hd, htori, fun x hx => (hgeo x hx).imp_right fun ⟨H, _⟩ => ⟨H⟩⟩, ?_⟩
    refine or_iff_not_imp_left.2 fun h x hx hF => ?_
    obtain ⟨H, hH⟩ := (hgeo x hx).resolve_left (not_nonempty_iff.2 hF)
    exact ⟨H, hH.resolve_right h⟩
  · rintro ⟨⟨hfin, hd, htori, hgeo⟩, h⟩
    refine ⟨hfin, hd, htori, fun x hx => or_iff_not_imp_left.2 fun hF => ?_⟩
    rcases h with h | h
    · obtain ⟨H⟩ := (hgeo x hx).resolve_left hF
      exact ⟨H, .inr h⟩
    · exact (h x hx (not_nonempty_iff.1 hF)).imp fun _ => .inl

end Space

section Connected

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
  [ConnectedSpace N]

/-- The hyperbolic pieces of a geometric family have finite volume when the manifold is bounded by
tori: they are atoroidal, and hyperbolisation gives them a structure of finite volume. -/
theorem hasFiniteVolumeOff_of_connected (hN : Manifold.IsOrientableB (𝓡∂ 3) N)
    (hirr : IsIrreducible N) (hb : HasToralBoundary N) {𝒯 : Set (Set N)}
    (h : IsGeometricFamily 𝒯) : HasFiniteVolumeOff (⋃₀ 𝒯) := by
  obtain ⟨φ, S, -, hS⟩ :=
    GeometricDecompositionSmoothing.exists_bandFamily h.1 h.2.1 h.2.2.1
  have hT := GeometricDecompositionUniqueness.isTorusDecomposition_tori hN hirr S (hS ▸ h.image φ)
  obtain ⟨c, hc, h0, hpiece⟩ := TorusFamily.exists_collar hT
  have hfin := TorusFamily.finite hT
  have hd := TorusFamily.pairwiseDisjoint hT
  have hinc := fun T (hT' : T ∈ S.tori) => TorusFamily.isIncompressibleTorus_of_mem hT hT'
  have hint := GeometricDecompositionUniqueness.range_subset_interior hfin hd hinc hc
  have hcomp := (GeometricDecompositionTransfer.torusFamily_of_pieces hfin hd hinc hc h0 hint
    (· < ⊤) fun x hx => by
      obtain ⟨_, _, hor, hirr'⟩ :=
        GeometricDecompositionUniqueness.piece_manifold hN hirr hfin hd hinc hc h0 hint hx
      rcases hpiece x hx with hF | ha
      · exact .inl hF
      refine GeometricDecompositionExistence.seifertFibration_or_completeStructure_of_toral hor
        hirr' ?_ (GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal hor hirr' ha)
      rcases S.tori.eq_empty_or_nonempty with he | hne
      · have hK := GeometricDecompositionUniqueness.connectedComponentIn_cut_eq_univ
          (S := ⋃₀ S.tori) (by rw [he, sUnion_empty]) c x
        rw [← TopManifold.boundary_eq_other_of_other hor.1]
        exact HasToralBoundary.of_isOpenEmbedding (f := Subtype.val)
          (hK ▸ isOpen_univ).isOpenEmbedding_subtypeVal
          (by rw [Subtype.range_coe, hK]; exact isClosed_univ) hb
      · refine (TorusUniqueness.isToralPiece_piece hfin hd hinc hc h0 hint hN hirr ?_ hne
          hx).nonempty_torus
        rwa [← TopManifold.boundary_eq_modelBoundary]).2
  intro x hx hF
  have hU : φ.symm ⁻¹' ⋃₀ 𝒯 = ⋃₀ S.tori := by
    rw [hS, ← φ.image_eq_preimage_symm, image_sUnion]
  have key := exists_volume_lt_top_of_preimage (f := φ.symm) φ.symm.isOpenEmbedding
    (by rw [φ.symm.range_coe]; exact isClosed_univ) (A := ⋃₀ 𝒯) (x := φ x)
  rw [φ.symm_apply_apply, hU] at key
  exact key hx (fun y hy hFy => (hcomp y hy).resolve_left (not_nonempty_iff.2 hFy)) hF

end Connected

section Compact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- **Geometric families.** In a compact, orientable, irreducible 3-manifold, with or without
boundary, the geometric families are the geometric decompositions. -/
theorem isGeometricFamily_iff (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    {𝒯 : Set (Set M)} : IsGeometricFamily 𝒯 ↔ IsGeometricDecomposition 𝒯 := by
  refine ⟨fun h => isGeometricDecomposition_iff.2 ⟨h, ?_⟩, fun h =>
    (isGeometricDecomposition_iff.1 h).1⟩
  refine or_iff_not_imp_left.2 fun hb x hx hF => ?_
  have hb' : HasToralBoundary M := not_not.1 fun h => hb ⟨inferInstance, h⟩
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨N, _, _, _, _, _, _, _, f, hf, hr, hN, hirrN⟩ := exists_model hM hirr
    (C := connectedComponent x) ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    isConnected_connectedComponent
  have hcl : IsClosed (range f) := hr ▸ isClosed_connectedComponent
  obtain ⟨y, rfl⟩ : x ∈ range f := hr ▸ mem_connectedComponent
  have hu := sUnion_pieceFamily (ι := PUnit.{u + 1}) (N := fun _ => N) (f := fun _ => f)
    (fun _ => hf) (fun _ => hcl) (fun T hT => (h.2.2.1 T hT).1) PUnit.unit
  refine exists_volume_lt_top_of_preimage hf hcl hx (hu ▸ ?_) hF
  exact hasFiniteVolumeOff_of_connected hN hirrN (hb'.of_isOpenEmbedding hf hcl)
    (h.pieceFamily (fun _ => hf) (fun _ => hcl) PUnit.unit)

end Compact

end Published2.Links.GeometricDecomposition
