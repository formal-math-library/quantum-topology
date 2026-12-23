/-
The vertices of the tree of a torus decomposition.
-/
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LatticeVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Tree
import Canon.Manifold3.GeometricDecomposition.Proofs.Uniqueness

/-!
# The vertices of the tree of a torus decomposition

The group of a piece is the stabiliser of its vertex, and the tori of the piece are the edges at the
vertex.  A piece with only tori in its boundary is Seifert fibred, or its vertex is a lattice
vertex.  A piece with another boundary component has no essential tori.

## Main results

* `UniversalPairing.IsTorusPiece.isGeomAtoroidal`: pieces with another boundary component.
* `UniversalPairing.exists_torusTree_planes`: the tori of a piece are the edges.
* `UniversalPairing.seifertFibration_or_isLatticeVertex`: pieces with only tori.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition SeifertFibration)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {C : TwoSidedCut M} {x₀ x : M}

/-- The boundary is disjoint from a collar in the interior. -/
theorem disjoint_torusBoundary (hint : range C.collar ⊆ (𝓡∂ 3).interior M) :
    Disjoint (torusBoundary M) (range C.collar) :=
  disjoint_left.2 fun _ hy hyC => (𝓡∂ 3).disjoint_interior_boundary.le_bot
    ⟨hint hyC, Canon.manifoldBoundary_eq_boundary.subset hy.1⟩

/-- The boundary tori lie off the cut surface. -/
theorem torusBoundary_subset_compl (hint : range C.collar ⊆ (𝓡∂ 3).interior M) :
    torusBoundary M ⊆ C.surfaceᶜ := fun y hy hyS =>
  disjoint_left.1 (disjoint_torusBoundary hint) hy ⟨(⟨y, hyS⟩, 0), C.collar_zero ⟨y, hyS⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The group of a piece embeds in the group of the manifold. -/
theorem IsTorusPiece.pieceHom_injective (hP : IsTorusPiece C x) (hx : x ∈ cutSet C.collar)
    (γ : Path x₀ x) : Injective (pieceHom hx γ) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp (hP.isPi1Injective _)

variable [T2Space M]

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The image of the group of a piece is the stabiliser of its vertex. -/
theorem range_pieceHom_inl {B : Set M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    (pieceHom hx γ).range = stabilizer (FundamentalGroup M x₀)
      (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) :
        Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B) := by
  rw [range_pieceHom]
  ext g
  simp [mem_stabilizer_iff]

variable [SecondCountableTopology M]

/-- A Seifert fibred piece meets no other components of the boundary than tori. -/
theorem IsTorusPiece.subset_torusBoundary {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hC : C.surface = ⋃₀ 𝒯) (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hP : IsTorusPiece C x)
    (hx : x ∈ cutSet C.collar) (S : SeifertFibration ↥(piece C x)) :
    piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M := fun z ⟨hzP, hzM⟩ => by
  have := hP.compactSpace
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  have hbd := hP.boundary_eq
  have htor : Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 ↥(piece C x)) ⟨z, hzP⟩ ≃ₜ
      Circle × Circle) := by
    obtain ⟨ht, -, cs, hcs, hor⟩ := S.isOrientableManifold
    let _ : ChartedSpace (EuclideanHalfSpace 3) ↥(piece C x) := cs
    have : IsManifold (modelWithCornersEuclideanHalfSpace 3) 1 ↥(piece C x) := hcs
    obtain ⟨μ⟩ := Manifold3.nonempty_rOrientation_compl_boundary hor
    have hbe : TopManifold.boundary 3 ↥(piece C x) = Canon.manifoldBoundary 3 ↥(piece C x) :=
      TopManifold.boundary_eq_other_of_other hP.isIrreducible.1
    rw [← hbe] at hbd ⊢
    exact (S.hasToroidalBoundary μ).nonempty_homeomorph_torus (hbd.superset (.inr hzM))
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  obtain ⟨e⟩ := nonempty_homeomorph_component_boundary (TorusFamily.finite h)
    (fun T hT => TorusFamily.isIncompressibleTorus_of_mem h hT) hc hint hx
    ⟨⟨z, hzP⟩, hbd.superset (.inr hzM)⟩ (hb ▸ hzM)
  obtain ⟨f⟩ := htor
  refine ⟨hzM, ?_⟩
  rw [hb]
  exact ⟨e.symm.trans f⟩

/-- **The outer pieces**, which meet another boundary component than a torus, have no essential
tori. -/
theorem IsTorusPiece.isGeomAtoroidal {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hC : C.surface = ⋃₀ 𝒯) (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hP : IsTorusPiece C x)
    (hx : x ∈ cutSet C.collar)
    (hout : ¬ piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M) :
    IsGeomAtoroidal ↥(piece C x) := by
  have := hP.compactSpace
  have := hP.connectedSpace
  exact Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal
    hP.isOrientableManifold hP.isIrreducible (hP.seifertFibration_or_isAtoroidal.resolve_left
      fun ⟨S⟩ => hout (hP.subset_torusBoundary h hC hint hx S))

variable [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]

omit [SecondCountableTopology M] in
/-- **The tori of a piece are the edges at its vertex.** -/
theorem exists_torusTree_planes (hP : IsTorusPiece C x)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x) :
    ∃ f : Piece (pieceBase hx) (pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M) →
        Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M),
      (∀ w, (torusTree C x₀ (torusBoundary_subset_compl hint)).Adj
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) (f w)) ∧
      Injective f ∧
      (∀ a, (torusTree C x₀ (torusBoundary_subset_compl hint)).Adj
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) a → ∃ w, f w = a) ∧
      ∀ g w, f (g • w) = pieceHom hx γ g • f w := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact exists_leafPlanes hx exists_nhds_loops_null hP.isPi1Injective γ isClosed_torusBoundary
    (disjoint_torusBoundary hint) (torusBoundary_subset_compl hint)

/-- **A piece with only tori in its boundary** is Seifert fibred, or its vertex is a lattice
vertex. -/
theorem seifertFibration_or_isLatticeVertex {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hC : C.surface = ⋃₀ 𝒯)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hP : IsTorusPiece C x)
    (htor : piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M) (hx : x ∈ cutSet C.collar)
    (γ : Path x₀ x) : Nonempty (SeifertFibration ↥(piece C x)) ∨
      IsLatticeVertex (FundamentalGroup M x₀) (torusTree C x₀ (torusBoundary_subset_compl hint))
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) := by
  refine or_iff_not_imp_left.2 fun hS => ?_
  obtain ⟨hX, hbd⟩ := hP.isToralPiece_of_boundary h hC hint hx htor
  have := hP.compactSpace
  have := hP.connectedSpace
  have hg := Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal
    hP.isOrientableManifold hP.isIrreducible (hP.seifertFibration_or_isAtoroidal.resolve_left hS)
  obtain ⟨S, hv⟩ :=
    (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX hg).resolve_left hS
  have hf := exists_torusTree_planes hP hint hx γ
  rw [← hbd] at hf
  obtain ⟨f, hadj, hinj, hsurj, hequiv⟩ := hf
  exact isLatticeVertex_of_planes hX S hv (hP.pieceHom_injective hx γ) (range_pieceHom_inl hx γ)
    hadj hinj hsurj hequiv

end UniversalPairing
