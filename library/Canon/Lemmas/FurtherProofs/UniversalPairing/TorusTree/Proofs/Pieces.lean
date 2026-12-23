/-
The pieces of a torus decomposition of a manifold with incompressible boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Ends
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar

/-!
# Pieces of a torus decomposition

A three-manifold with incompressible boundary is cut along the tori of a torus decomposition, or
not at all.  The pieces are compact, connected, orientable and irreducible.  Their boundaries
consist of the ends of the band and of components of the boundary of the manifold, and they are
incompressible.

## Main definitions

* `UniversalPairing.IsTorusPiece`: these properties.

## Main results

* `UniversalPairing.isTorusPiece`: the pieces have them.
* `UniversalPairing.IsTorusPiece.isToralPiece`: the pieces with only tori in the boundary.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon (TwoSidedCut)
open Manifold3 (SeifertFibration IsAtoroidal IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- The piece of a cut manifold at a point is a compact connected orientable irreducible manifold,
Seifert fibred or atoroidal, injective in the manifold and with an injective boundary, which
consists of the ends of the band and of the boundary of the manifold. -/
structure IsTorusPiece {M : Type} [TopologicalSpace M] (C : TwoSidedCut M) (x : M) : Prop where
  compactSpace : CompactSpace ↥(piece C x)
  connectedSpace : ConnectedSpace ↥(piece C x)
  isOrientableManifold : Canon.IsOrientableManifold 3 ↥(piece C x)
  isIrreducible : Canon.IsIrreducible ↥(piece C x)
  isPi1Injective : Canon.IsPi1Injective (piece C x)
  boundary_eq : Canon.manifoldBoundary 3 ↥(piece C x) =
    pieceEnds C x ∪ Subtype.val ⁻¹' Canon.manifoldBoundary 3 M
  boundary_nonempty : (Canon.manifoldBoundary 3 ↥(piece C x)).Nonempty
  isPi1Injective_boundary : Canon.IsPi1Injective (Canon.manifoldBoundary 3 ↥(piece C x))
  seifertFibration_or_isAtoroidal :
    Nonempty (SeifertFibration ↥(piece C x)) ∨ IsAtoroidal ↥(piece C x)

/-- A piece with only tori in its boundary is a toral piece. -/
theorem IsTorusPiece.isToralPiece {M : Type} [TopologicalSpace M] {C : TwoSidedCut M} {x : M}
    (h : IsTorusPiece C x) (htor : ∀ z ∈ Canon.manifoldBoundary 3 ↥(piece C x),
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 ↥(piece C x)) z ≃ₜ
        Circle × Circle)) : IsToralPiece ↥(piece C x) :=
  ⟨h.compactSpace, h.connectedSpace, h.isOrientableManifold, h.isIrreducible, h.boundary_nonempty,
    htor, h.isPi1Injective_boundary⟩

/-- The union of the boundary components that are tori. -/
def torusBoundary (M : Type*) [TopologicalSpace M] : Set M :=
  {y ∈ Canon.manifoldBoundary 3 M |
    Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) y ≃ₜ Circle × Circle)}

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **The pieces of a torus decomposition** of a manifold with incompressible boundary, where the
boundary is not empty or the manifold is cut. -/
theorem isTorusPiece (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {C : TwoSidedCut M}
    (hne : (C.surface ∪ Canon.manifoldBoundary 3 M).Nonempty)
    (hC : C.surface = ⋃₀ 𝒯) (hint : range C.collar ⊆ (𝓡∂ 3).interior M) {x : M}
    (hx : x ∈ cutSet C.collar) : IsTorusPiece C x := by
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hMt)
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hsurf := manifoldInterior_sUnion_tori hfin hd hinc
  set E := c '' {p : ↥(⋃₀ 𝒯) × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  set A := E ∪ (𝓡∂ 3).boundary M
  set P := connectedComponentIn (cutSet c) x
  have hcopy := exists_end_torus hfin hd hinc hc h0 hint
  have hball : ∀ z ∈ E, ∀ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsEmbedding f → ¬ connectedComponentIn E z ⊆ range f := fun z hz f hf hsub => by
    obtain ⟨g, -, hzg, hgE, -, hgi⟩ := hcopy z hz
    exact not_range_subset_ball hgi hf
      (((isPreconnected_range g.continuous).subset_connectedComponentIn hzg hgE).trans hsub)
  have hPc : IsClosed P := isClosed_piece hc hx
  have hbP : Canon.manifoldBoundary 3 P = Subtype.val ⁻¹' A :=
    manifoldBoundary_piece hS hc hx
  have hAcut := ends_union_boundary_subset hc hint
  have hPinj : Canon.IsPi1Injective P := isPi1Injective_piece hfin hd hinc hc h0 x
  rw [Canon.manifoldBoundary_eq_boundary] at hne hinj
  -- the ends and the boundary
  have hA : Canon.IsPi1Injective A :=
    isPi1Injective_of_forall_isClopen fun y hy => by
      rcases hy with hy | hy
      · obtain ⟨g, hge, hyg, hgE, hgc, hgi⟩ := hcopy y hy
        refine ⟨range g, hgE.trans subset_union_left, hgc, hyg, ?_⟩
        exact Canon.isPi1Injective_range hge fun a l hl => Path.Homotopic.Quotient.eq.1
          ((Canon.fundamentalGroup_map_injective_iff g a).1 (hgi a) _
            (Path.Homotopic.Quotient.eq.2 hl))
      · exact ⟨_, subset_union_right, isClopen_boundary_ends hfin hinc hc hint, hy, hinj⟩
  have hPA : IsClopen (Subtype.val ⁻¹' P : Set A) := by
    refine ⟨hPc.preimage continuous_subtype_val, ?_⟩
    obtain ⟨O, hO, hOP⟩ := exists_isOpen_inter_cut hS hc hx
    convert hO.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext z
    show (z : M) ∈ P ↔ _
    rw [show P = O ∩ cutSet c from hOP.symm]
    exact ⟨And.left, fun hz => ⟨hz, hAcut z.2⟩⟩
  have hbinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 P) := by
    rw [hbP]
    intro y
    let k : C(↥(Subtype.val ⁻¹' A : Set P), ↥(A ∩ P)) :=
      ⟨fun z => ⟨z.1.1, z.2, z.1.2⟩, by fun_prop⟩
    let k' : C(↥(A ∩ P), ↥(Subtype.val ⁻¹' A : Set P)) :=
      ⟨fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩, by fun_prop⟩
    have hk : Injective (FundamentalGroup.map k y) := Canon.fundamentalGroup_map_injective_of_comp
      (g := k') (Canon.fundamentalGroup_map_id_injective _)
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M))) fun a b hab => hk ?_
    refine isPi1Injective_inter_of_isClopen hA hPA (k y) ?_
    rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
    exact hab
  refine
    { compactSpace := isCompact_iff_compactSpace.1 hPc.isCompact
      connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
      isOrientableManifold := isOrientableManifold_piece hS hc hx hsurf hor
      isIrreducible := isIrreducible_piece hS hc hx hsurf hirr' hball
      isPi1Injective := hPinj
      boundary_eq := ?_
      boundary_nonempty := ?_
      isPi1Injective_boundary := hbinj
      seifertFibration_or_isAtoroidal := ?_ }
  · rw [Canon.manifoldBoundary_eq_boundary (M := M)]
    exact hbP
  · by_contra h0'
    rw [not_nonempty_iff_eq_empty] at h0'
    have huniv : P = univ := IsClopen.eq_univ ⟨hPc, isOpen_iff_mem_nhds.2 fun z hz =>
      mem_nhds_piece hS hc hx hz fun hzE => by
        have h1 : (⟨z, hz⟩ : P) ∈ Canon.manifoldBoundary 3 P := hbP.superset (.inl hzE)
        rw [h0'] at h1
        exact h1⟩ ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨b, hb | hb⟩ := hne
    · exact connectedComponentIn_subset _ _ (huniv.superset (mem_univ b))
        ⟨(⟨b, hb⟩, 0), by norm_num, h0 ⟨b, hb⟩⟩
    · have h1 : (⟨b, huniv ▸ mem_univ b⟩ : P) ∈ Canon.manifoldBoundary 3 P := hbP.superset (.inr hb)
      rw [h0'] at h1
      exact h1
  · obtain ⟨c', hc', hc'0, hpiece⟩ := TorusFamily.exists_collar h
    obtain ⟨φ, hφ⟩ := exists_homeomorph_collar hS hc hc' h0 hc'0
    obtain ⟨y, hy, rfl⟩ := hφ.superset hx
    show Nonempty (SeifertFibration ↥(connectedComponentIn (cutSet c) (φ y))) ∨
      IsAtoroidal ↥(connectedComponentIn (cutSet c) (φ y))
    rw [cutSet, ← hφ, ← φ.image_connectedComponentIn hy]
    exact (hpiece y hy).imp (fun ⟨F⟩ => ⟨F.map (φ.image _)⟩)
      (TorusFamily.isAtoroidal_congr (φ.image _))

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A piece that meets no other boundary components than tori is a toral piece, bounded by the ends
of the band and by these tori. -/
theorem IsTorusPiece.isToralPiece_of_boundary {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {C : TwoSidedCut M} (hC : C.surface = ⋃₀ 𝒯)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) {x : M} (hx : x ∈ cutSet C.collar)
    (hP : IsTorusPiece C x) (htor : piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M) :
    IsToralPiece ↥(piece C x) ∧ Canon.manifoldBoundary 3 ↥(piece C x) =
      pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M := by
  have hbd := hP.boundary_eq
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  refine ⟨hP.isToralPiece fun z hz => ?_, hbd.trans (congrArg _ (Subset.antisymm
    (fun z hz => htor ⟨z.2, hz⟩) fun z hz => hz.1))⟩
  rcases hbd.subset hz with hzE | hzM
  · exact nonempty_torus_component_end hfin hd hinc hc h0 hint hx ⟨z, hz⟩ hzE
  · have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
    have hzM' : (z : M) ∈ (𝓡∂ 3).boundary M := hb.subset hzM
    obtain ⟨e⟩ := nonempty_homeomorph_component_boundary hfin hinc hc hint hx ⟨z, hz⟩ hzM'
    obtain ⟨-, ⟨e'⟩⟩ := htor ⟨z.2, hzM⟩
    rw [hb] at e'
    exact ⟨e.trans e'⟩

end UniversalPairing
