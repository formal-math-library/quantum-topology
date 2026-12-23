/-
The pieces of a manifold bounded by a surface, cut along tori, which meet the surface.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.FurtherProofs.UniversalPairing.FinitePresentation
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.GeometricDecomposition.Proofs.BandPieces

/-!
# The pieces at the boundary

Let `A` be a three-manifold with boundary `S`, with finitely many disjoint collared tori inside.
The boundary lies in the manifold that is cut open, and each component of `S` is a component of the
boundary of its piece.  The pieces are compact manifolds with finitely presented fundamental groups,
which embed in that of `A`.

## Main results

* `UniversalPairing.boundaryInclusion_mem_piece`: a component of `S` lies in one piece.
* `UniversalPairing.connectedComponentIn_boundary_piece`: it is a component of its boundary.
* `UniversalPairing.isFinitelyPresented_piece`, `UniversalPairing.peripheral_piece_injective`: the
  fundamental group of a piece.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- A connected closed part with closed complement in a set is a component. -/
theorem connectedComponentIn_eq_of_isClosed {X : Type*} [TopologicalSpace X] {T C : Set X} {x : X}
    (hC : IsPreconnected C) (hx : x ∈ C) (hCT : C ⊆ T) (hcl : IsClosed C)
    (hdiff : IsClosed (T \ C)) : connectedComponentIn T x = C := by
  refine (Or.resolve_right (isPreconnected_iff_subset_of_disjoint_closed.1
    isPreconnected_connectedComponentIn C (T \ C) hcl hdiff ?_ ?_) fun h => ?_).antisymm
    (hC.subset_connectedComponentIn hx hCT)
  · rw [union_sdiff_cancel hCT]
    exact connectedComponentIn_subset T x
  · rw [disjoint_sdiff_right.inter_eq, inter_empty]
  · exact (h (mem_connectedComponentIn (hCT hx))).2 hx

variable {S : ClosedOrientedManifold 2} (A : SigmaManifold S) (F : TopBandFamily A.carrier)

/-- The boundary avoids the bands. -/
theorem boundaryInclusion_mem_cut (s : S.carrier) : boundaryInclusion A s ∈ F.cut := by
  have hs : boundaryInclusion A s ∈ (𝓡∂ 3).boundary A.carrier :=
    A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self s
  simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists]
  rintro i ⟨p, -, hp⟩
  have h := F.range_subset_interior i ⟨p, hp⟩
  rw [TopManifold.other_manifoldInterior_eq_modelInterior] at h
  exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3)).notMem_of_mem_left h hs

/-- A component of the boundary lies in one piece. -/
theorem boundaryInclusion_mem_piece {s t : S.carrier} (ht : t ∈ connectedComponent s) :
    boundaryInclusion A t ∈ F.piece (boundaryInclusion A s) :=
  (isPreconnected_connectedComponent.image _
    (boundaryInclusion A).continuous.continuousOn).subset_connectedComponentIn
    ⟨s, mem_connectedComponent, rfl⟩
    (image_subset_iff.2 fun t _ => mem_preimage.2 (boundaryInclusion_mem_cut A F t)) ⟨t, ht, rfl⟩

/-- The manifold is second countable. -/
theorem secondCountableTopology_carrier : SecondCountableTopology A.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) A.carrier

variable {F} {x : A.carrier} (hx : x ∈ F.cut)
include hx

/-- A piece is a manifold. -/
theorem isTopologicalManifold_piece : TopManifold.IsTopologicalManifold 3 (F.piece x) :=
  have := secondCountableTopology_carrier A
  .ofOther (F.isTopologicalManifoldWithBoundary_piece hx)

/-- A piece is compact. -/
theorem compactSpace_piece : CompactSpace (F.piece x) :=
  isCompact_iff_compactSpace.1 (F.isClosed_piece hx).isCompact

/-- A piece is connected. -/
theorem connectedSpace_piece : ConnectedSpace (F.piece x) :=
  isConnected_iff_connectedSpace.1 ⟨⟨x, F.mem_piece hx⟩, F.isPreconnected_piece x⟩

/-- The fundamental group of a piece is finitely presented. -/
theorem isFinitelyPresented_piece (y : F.piece x) :
    Group.IsFinitelyPresented (FundamentalGroup (F.piece x) y) := by
  have h := isTopologicalManifold_piece A hx
  have := h.locallyPathConnectedSpace
  have := compactSpace_piece A hx
  have := connectedSpace_piece A hx
  have := h.pathConnectedSpace
  exact FurtherProofs.isFinitelyPresented_fundamentalGroup h.semilocallySimplyConnected y

/-- The boundary of a piece. -/
theorem boundary_piece : TopManifold.boundary 3 (F.piece x) =
    Subtype.val ⁻¹' (F.ends ∪ range (boundaryInclusion A)) := by
  have := secondCountableTopology_carrier A
  rw [(isTopologicalManifold_piece A hx).boundary_eq_other, F.manifoldBoundary_piece hx,
    Canon.manifoldBoundary_eq_boundary]
  exact congrArg (fun B => Subtype.val ⁻¹' (F.ends ∪ B)) A.isBoundary_boundaryMap.2.2.1.symm

/-- **A component of the surface is a component of the boundary of its piece.** -/
theorem connectedComponentIn_boundary_piece {s : S.carrier}
    (h : ∀ t ∈ connectedComponent s, boundaryInclusion A t ∈ F.piece x) :
    connectedComponentIn (TopManifold.boundary 3 (F.piece x))
      (componentMap (boundaryInclusion A) h (componentPoint s)) =
        range (componentMap (boundaryInclusion A) h) := by
  have := compactSpace_piece A hx
  have hloc : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hf : IsEmbedding (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1
  have : CompactSpace (connectedComponent s) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : PreconnectedSpace (connectedComponent s) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have hends : ∀ t, boundaryInclusion A t ∉ F.ends := fun t ht => by
    have h1 := F.ends_subset_interior ht
    rw [TopManifold.other_manifoldInterior_eq_modelInterior] at h1
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3)).notMem_of_mem_left h1
      (A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self t)
  rw [boundary_piece A hx]
  refine connectedComponentIn_eq_of_isClosed (isPreconnected_range (ContinuousMap.continuous _))
    (mem_range_self _) ?_ (isCompact_range (ContinuousMap.continuous _)).isClosed ?_
  · rintro _ ⟨t, rfl⟩
    exact Or.inr ⟨t, rfl⟩
  · have hc : IsCompact (connectedComponent s)ᶜ :=
      isOpen_connectedComponent.isClosed_compl.isCompact
    convert (F.isClosed_ends.union (hc.image hf.continuous).isClosed).preimage
      continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨hy | ⟨t, ht⟩, hn⟩
      · exact Or.inl hy
      · exact Or.inr ⟨t, fun h' => hn ⟨⟨t, h'⟩, Subtype.ext ht⟩, ht⟩
    · rintro (hy | ⟨t, ht, hty⟩)
      · refine ⟨Or.inl hy, fun ⟨t, ht⟩ => hends t ?_⟩
        rwa [show boundaryInclusion A t = y from congrArg Subtype.val ht]
      · refine ⟨Or.inr ⟨t, hty⟩, fun ⟨t', ht'⟩ => ht ?_⟩
        rw [hf.injective (hty.trans (congrArg Subtype.val ht').symm)]
        exact t'.2

/-- A component of the boundary of a piece which is no torus is a component of the surface. -/
theorem exists_boundaryInclusion_eq {y : F.piece x} (hy : y ∈ TopManifold.boundary 3 (F.piece x))
    (h : IsEmpty (connectedComponentIn (TopManifold.boundary 3 (F.piece x)) y ≃ₜ
      Circle × Circle)) : ∃ s, boundaryInclusion A s = y := by
  have := secondCountableTopology_carrier A
  have hy' : (y : A.carrier) ∈ F.ends ∪ range (boundaryInclusion A) := by
    rwa [boundary_piece A hx] at hy
  refine hy'.resolve_left fun he => ?_
  rw [(isTopologicalManifold_piece A hx).boundary_eq_other] at hy h
  exact h.false (Manifold3.GeometricDecompositionTransfer.nonempty_torus_component_piece F hx
    ⟨y, hy⟩ fun hb => absurd (F.ends_subset_interior he) hb).some

omit hx in
/-- The fundamental group of a piece embeds in that of the manifold, along any arc. -/
theorem peripheral_piece_injective {a : A.carrier} {y : F.piece x}
    (g : Path a (inclusionMap (F.piece x) y)) :
    Injective (peripheral (inclusionMap (F.piece x)) g) :=
  have := secondCountableTopology_carrier A
  (peripheral_injective_iff _ g).2 (F.isPi1Injective_piece x y)

end UniversalPairing
