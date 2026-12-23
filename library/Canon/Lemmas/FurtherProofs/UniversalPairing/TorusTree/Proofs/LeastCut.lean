/-
Cuts along the tori of a least decomposition, and the kinds of the vertices of their trees.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Decomposition
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SeifertVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Vertices

/-!
# Least cuts along tori

A compact connected orientable irreducible three-manifold with boundary is cut along the tori of a
decomposition without superfluous tori.  If its boundary is incompressible, then the vertices of the
tree of this cut are outer vertices, lattice vertices, Seifert vertices and Klein vertices.

## Main definitions

* `UniversalPairing.IsLeastCut`: the cut.

## Main results

* `UniversalPairing.exists_isLeastCut`
* `UniversalPairing.IsLeastCut.vertex`: the kinds of the vertices.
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
  {C : TwoSidedCut M}

/-- The surface of the cut is the union of the tori of a decomposition without superfluous tori. -/
def IsLeastCut (C : TwoSidedCut M) : Prop :=
  ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧
    (∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) ∧ C.surface = ⋃₀ 𝒯

/-- The collar of a least cut lies in the interior. -/
theorem IsLeastCut.range_subset_interior [T2Space M] (h : IsLeastCut C) :
    range C.collar ⊆ (𝓡∂ 3).interior M := by
  obtain ⟨𝒯, h, -, hC⟩ := h
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  exact Manifold3.GeometricDecompositionUniqueness.range_subset_interior (TorusFamily.finite h)
    (TorusFamily.pairwiseDisjoint h) (fun T hT => TorusFamily.isIncompressibleTorus_of_mem h hT) hc

variable [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A manifold with boundary has a least cut.** -/
theorem exists_isLeastCut (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hne : (Canon.manifoldBoundary 3 M).Nonempty) :
    ∃ C : TwoSidedCut M, IsLeastCut C := by
  obtain ⟨𝒯, h, hleast⟩ := exists_minimal_isTorusDecomposition hM hirr hne
  obtain ⟨c, hc, h0, -⟩ := TorusFamily.exists_collar h
  refine ⟨⟨⋃₀ 𝒯, c, (TorusFamily.finite h).isCompact_sUnion fun T hT => ?_, hc, h0⟩,
    𝒯, h, hleast, rfl⟩
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
  exact isCompact_iff_compactSpace.2 φ.compactSpace

/-- **The pieces of a least cut.** -/
theorem IsLeastCut.isTorusPiece (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    (hne : (Canon.manifoldBoundary 3 M).Nonempty) {x : M} (hx : x ∈ cutSet C.collar) :
    IsTorusPiece C x :=
  have hint := h.range_subset_interior
  have ⟨_, h, _, hC⟩ := h
  UniversalPairing.isTorusPiece hM hirr hinj h (hne.mono subset_union_right) hC hint hx

/-- **The kinds of the vertices.**  A piece meets a boundary component that is not a torus, and then
it has no essential tori, or its vertex is a lattice vertex, a Seifert vertex or a Klein vertex. -/
theorem IsLeastCut.vertex (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    (hne : (Canon.manifoldBoundary 3 M).Nonempty) {x₀ x : M} (hx : x ∈ cutSet C.collar)
    (γ : Path x₀ x) (hnc : ¬ ∀ a b : FundamentalGroup ↥(piece C x) (pieceBase hx), Commute a b) :
    (¬ piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M ∧
        IsGeomAtoroidal ↥(piece C x)) ∨
      IsLatticeVertex (FundamentalGroup M x₀)
        (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) ∨
      (∃ (S : SeifertFibration ↥(piece C x)) (u : FundamentalGroup ↥(piece C x) (pieceBase hx)),
        TorusFamily.IsOrbitClass S u ∧
        IsSeifertVertex (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
          (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) (pieceHom hx γ u)) ∨
      IsKleinVertex (FundamentalGroup M x₀)
        (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) := by
  have hint := h.range_subset_interior
  have hP := h.isTorusPiece hM hirr hinj hne hx
  obtain ⟨𝒯, h, hleast, hC⟩ := h
  by_cases hout : piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M
  · right
    rcases seifertFibration_or_isLatticeVertex h hC hint hP hout hx γ with ⟨⟨S⟩⟩ | hv
    · obtain ⟨hX, hbd⟩ := hP.isToralPiece_of_boundary h hC hint hx hout
      have := hP.compactSpace
      have := hP.connectedSpace
      obtain ⟨u, hu⟩ := exists_isOrbitClass S (pieceBase hx)
      have hf := exists_torusTree_planes hP hint hx γ
      rw [← hbd] at hf
      obtain ⟨f, hadj, hinj, hsurj, hequiv⟩ := hf
      rcases isSeifertVertex_or_isKleinVertex hX hu (hP.pieceHom_injective hx γ)
        (range_pieceHom_inl hx γ) hadj hinj hsurj hequiv with hv | hv | hv
      exacts [.inr (.inl ⟨S, u, hu, hv⟩), .inr (.inr hv), absurd hv hnc]
    · exact .inl hv
  · exact .inl ⟨hout, hP.isGeomAtoroidal h hC hint hx hout⟩

end UniversalPairing
