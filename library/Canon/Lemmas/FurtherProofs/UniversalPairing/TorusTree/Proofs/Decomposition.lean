/-
Torus decompositions of three-manifolds with any boundary.
-/
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Manifold3.GeometricDecomposition.Proofs.BandPieces
import Canon.Manifold3.GeometricDecomposition.Proofs.ChamberExistence
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Torus decompositions of manifolds with boundary

A compact connected orientable irreducible three-manifold with boundary has finitely many tori along
which all pieces are geometrically atoroidal.  A geometrically atoroidal manifold with boundary is
Seifert fibred or atoroidal, also if some boundary component is not a torus.  So the manifold has a
torus decomposition, and one without superfluous tori.

## Main results

* `UniversalPairing.seifertFibration_or_isAtoroidal`
* `UniversalPairing.exists_minimal_isTorusDecomposition`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3 (SeifertFibration IsAtoroidal IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness

namespace UniversalPairing

/-- **Geometrically atoroidal manifolds with boundary** are Seifert fibred or atoroidal. -/
theorem seifertFibration_or_isAtoroidal {P : Type} [TopologicalSpace P] [CompactSpace P]
    [ConnectedSpace P] (hor : Canon.IsOrientableManifold 3 P) (hirr : Canon.IsIrreducible P)
    (hne : (Canon.manifoldBoundary 3 P).Nonempty) (hg : IsGeomAtoroidal P) :
    Nonempty (SeifertFibration P) ∨ IsAtoroidal P := by
  have hP := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hbd := TopManifold.boundary_eq_other_of_other hor.1
  by_cases htor : ∀ z ∈ Canon.manifoldBoundary 3 P,
      Nonempty (↥(connectedComponentIn (Canon.manifoldBoundary 3 P) z) ≃ₜ Circle × Circle)
  · have : T2Space P := hP.t2Space
    have : SecondCountableTopology P := hP.secondCountableTopology
    obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hP
    rcases isPi1Injective_manifoldBoundary_or_solidTorus hirr htor with hinj | ⟨⟨e⟩⟩
    · have hX : IsToralPiece P := ⟨inferInstance, inferInstance, hor, hirr, hne, htor, hinj⟩
      exact (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX hg).imp_right
        fun ⟨S, _⟩ => hX.isAtoroidal S
    · exact .inl ⟨Manifold3.nonempty_seifertFibration_solidTorus.some.map
        ((Homeomorph.prodComm _ _).trans e.symm)⟩
  · push Not at htor
    obtain ⟨x, hx, hxt⟩ := htor
    rw [← hbd] at hx hxt
    obtain ⟨S⟩ := Manifold3.exists_completeStructure_compl_boundary P hor hirr.toManifold3
      ⟨x, hx, hxt⟩ hg
    exact .inr (Manifold3.isAtoroidal_of_isOrientableManifold hor S)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A manifold with boundary has a torus decomposition** without superfluous tori. -/
theorem exists_minimal_isTorusDecomposition (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hne : (Canon.manifoldBoundary 3 M).Nonempty) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧
      ∀ 𝒯' ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒯' := by
  refine Manifold3.exists_isTorusDecomposition_minimal_of_exists ?_
  obtain ⟨S, hS⟩ := Manifold3.GeometricDecompositionExistence.exists_topBandFamily hM hirr
  have hMt : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  -- the tori become smooth
  obtain ⟨h, S', -, hS'⟩ := Manifold3.GeometricDecompositionSmoothing.exists_bandFamily
    (𝒯 := range fun i => range fun k => S.band i (k, 0)) (finite_range _) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact (S.pairwise_disjoint fun h => hij (by rw [h])).mono
        (range_comp_subset_range (fun k => (k, (0 : ℝ))) (S.band i))
        (range_comp_subset_range (fun k => (k, (0 : ℝ))) (S.band j))) (by
      rintro _ ⟨i, rfl⟩
      let e : Circle × Circle ≃ₜ ↥(range fun k => S.band i (k, 0)) :=
        ((S.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
      exact ⟨⟨e.symm⟩, Manifold3.isTwoSided_range_of_isOpenEmbedding_real (S.isOpenEmbedding i),
        (Manifold3.isLoopIncompressible_of_isPi1Injective
          (TopManifold.isTopologicalManifold_torus.of_homeomorph e)
          (S.isPi1Injective i)).isIncompressible_of_torus hMt ⟨e.symm⟩⟩)
  have hU : ⋃₀ S'.tori = h '' S.middle := by
    rw [hS', TopBandFamily.middle, image_sUnion]
  obtain ⟨c₀, hc₀, h₀, hcut, hends, -⟩ := S.exists_collar
  -- their collar
  let e : ↥(⋃₀ S'.tori) ≃ₜ ↥S.middle := (Homeomorph.setCongr hU).trans (h.image S.middle).symm
  have he : ∀ x, h (e x) = x := fun x =>
    congrArg Subtype.val ((h.image S.middle).apply_symm_apply (Homeomorph.setCongr hU x))
  let c : ↥(⋃₀ S'.tori) × ℝ → M := fun p => h (c₀ (e p.1, p.2))
  have hc : IsOpenEmbedding c := h.isOpenEmbedding.comp
    (hc₀.comp (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hcutc : cutSet c = h '' S.cut := by
    rw [← hcut, cutSet, cutSet, h.image_compl, ← image_comp]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(e p.1, p.2), hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(e.symm p.1, p.2), hp, by simp [c]⟩
  have h0 : ∀ x, c (x, 0) = x := fun x => by
    show h (c₀ (e x, 0)) = x
    rw [h₀, he]
  refine ⟨S'.tori, S'.finite_tori, S'.pairwiseDisjoint_tori, fun T hT =>
    S'.isIncompressibleTorus hT, cutSet c,
    isCutAlong_of_collar hc h0 (isClosed_band S'.isCompact_union hc), fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hcutc.subset hx
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hbP := S.manifoldBoundary_piece hy
  have hPc := S.isClosed_piece hy
  have : CompactSpace ↥(S.piece y) := isCompact_iff_compactSpace.1 hPc.isCompact
  have : ConnectedSpace ↥(S.piece y) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have hPne : (Canon.manifoldBoundary 3 ↥(S.piece y)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, hbP] at hn
    have huniv : S.piece y = univ := by
      refine IsClopen.eq_univ ⟨hPc, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩ ⟨y, S.mem_piece hy⟩
      have hzE : z ∉ S.ends := fun hzE =>
        notMem_empty (⟨z, hz⟩ : ↥(S.piece y)) (hn.subset (.inl hzE))
      have hpc : connectedComponentIn (cutSet c₀) y = S.piece y := by
        rw [TopBandFamily.piece, hcut]
      rw [← hpc] at hz ⊢
      exact mem_nhds_piece S.isCompact_middle hc₀ (hcut.superset hy) hz (hends ▸ hzE)
    obtain ⟨b, hb⟩ := hne
    exact notMem_empty (⟨b, huniv ▸ mem_univ b⟩ : ↥(S.piece y)) (hn.subset (.inr hb))
  have hP := seifertFibration_or_isAtoroidal (S.isOrientableManifold_piece hy hor)
    (S.isIrreducible_piece hy (hirr.toOther hMt)) hPne (hS y hy)
  have hi : h '' S.piece y = connectedComponentIn (cutSet c) (h y) := by
    rw [hcutc, TopBandFamily.piece, h.image_connectedComponentIn hy]
  exact hi ▸ hP.imp (fun ⟨F⟩ => ⟨F.map (h.image _)⟩)
    (NormalSurfaces.TorusFamily.isAtoroidal_congr (h.image _))

end UniversalPairing
