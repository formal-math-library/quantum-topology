/-
The pieces of a part that do not meet its boundary are pieces of the union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BandCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.BandVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SubCut

/-!
# Pieces of a part of a union

Let a closed three-manifold be the union of two manifolds `A` and `B`, and let `A` be cut along
tori.  The union is cut along some of these tori.  A piece of `A` that does not meet the boundary of
`A`, and all of whose tori are among them, is a piece of the union.

## Main results

* `UniversalPairing.piece_unionBands`: the piece.
* `UniversalPairing.exists_isVertexModel_unionBands`: its vertices have a common model.
-/

open scoped Manifold
open BordismB Function LowDimensionalTopology.Chambers MulAction NormalSurfaces.TorusUniqueness Set Topology
open FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

/-- Homotopic arcs give the same homomorphism. -/
theorem peripheral_congr {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] (f : C(S, M))
    {a : M} {s : S} {g g' : Path a (f s)} (h : g.Homotopic g') :
    peripheral f g = peripheral f g' := by
  refine MonoidHom.ext fun c => ?_
  rw [peripheral_apply, peripheral_apply, Path.Homotopic.Quotient.eq.2 h]

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  {C : TwoSidedCut A.carrier} {N : Set A.carrier} {hN : N ⊆ C.surface}
  {hN' : IsClopen (Subtype.val ⁻¹' N : Set C.surface)} {F : TopBandFamily A.carrier}
  (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))

/-- The ends of the bands in a union. -/
theorem ends_unionBands : (unionBands h F hi).ends = i '' F.ends := by
  rw [TopBandFamily.ends, TopBandFamily.ends, image_iUnion]
  exact iUnion_congr fun k => image_comp i (F.band k) _

variable (hcut : F.cut = cutSet (subCut C hN hN').collar) {x : A.carrier}
  (hx : x ∈ cutSet C.collar) (hbd : Disjoint (piece C x) (range (boundaryInclusion A)))
  (hxN : ∀ (s : C.surface) (t : ℝ), (t = 1 ∨ t = -1) → C.collar (s, t) ∈ piece C x →
    (s : A.carrier) ∈ N)
include hcut hx hbd hxN

/-- **A piece of a part is a piece of the union**, if it does not meet the boundary and all of its
tori are kept. -/
theorem piece_unionBands : (unionBands h F hi).piece (i x) = i '' piece C x := by
  have := secondCountableTopology_carrier A
  have hemb := isClosedEmbedding_unionLeft h
  have hc := C.isOpenEmbedding
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_cut C.isCompact hc hx
  let R : Set A.carrier := C.collar '' {p | (p.1 : A.carrier) ∉ N ∧ p.2 ∈ Icc (-1 : ℝ) 1}
  have hR : IsClosed R := by
    have := isCompact_iff_compactSpace.1 C.isCompact
    exact ((hN'.compl.isClosed.isCompact.prod isCompact_Icc).image hc.continuous).isClosed
  have hK : IsClosed (range j ∪ i '' (O ∩ Rᶜ)ᶜ) :=
    (isCompact_range h.2.2.2.1.continuous).isClosed.union
      (hemb.isClosedMap _ (hO.inter hR.isOpen_compl).isClosed_compl)
  have hsub : i '' piece C x ⊆ (unionBands h F hi).cut \ (range j ∪ i '' (O ∩ Rᶜ)ᶜ) := by
    rintro _ ⟨p, hp, rfl⟩
    have hpC := connectedComponentIn_subset _ _ hp
    rw [cut_unionBands, hcut]
    refine ⟨.inl ⟨p, ?_, rfl⟩, ?_⟩
    · rintro ⟨⟨s, t⟩, ht, rfl⟩
      exact hpC ⟨(⟨s, hN s.2⟩, t), ht, rfl⟩
    · rintro (hj | ⟨q, hq, e⟩)
      · exact disjoint_left.1 hbd hp ((unionLeft_mem_range h).1 hj)
      · obtain rfl := h.2.2.2.2.1 e
        refine hq ⟨(hOeq.superset hp).1, ?_⟩
        rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        refine hs (hxN s t ?_ hp)
        by_contra! hne
        exact hpC ⟨(s, t), ⟨ht.1.lt_of_ne hne.2.symm, ht.2.lt_of_ne hne.1⟩, rfl⟩
  refine connectedComponentIn_eq_of_isClosed
    (isPreconnected_connectedComponentIn.image i hemb.continuous.continuousOn)
    ⟨x, mem_connectedComponentIn hx, rfl⟩ (fun y hy => (hsub hy).1)
    (hemb.isClosedMap _ (isClosed_piece hc hx)) ?_
  convert (unionBands h F hi).isClosed_cut.inter hK using 1
  refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) fun y hy => ⟨hy.1, fun h' => (hsub h').2 hy.2⟩
  by_contra hyO
  rw [mem_union, not_or] at hyO
  have hy' := hy.1
  rw [cut_unionBands, hcut] at hy'
  obtain ⟨p, hp, rfl⟩ := hy'.resolve_right hyO.1
  have hp' : p ∈ O ∩ Rᶜ := by_contra fun h => hyO.2 ⟨p, h, rfl⟩
  refine hy.2 ⟨p, hOeq.subset ⟨hp'.1, ?_⟩, rfl⟩
  rintro ⟨⟨s, t⟩, ht, rfl⟩
  by_cases hs : (s : A.carrier) ∈ N
  · exact hp ⟨(⟨s, hs⟩, t), ht, rfl⟩
  · exact hp'.2 ⟨(s, t), ⟨hs, Ioo_subset_Icc_self ht⟩, rfl⟩

variable (hends : F.ends = (subCut C hN hN').collar '' {p | p.2 = 1 ∨ p.2 = -1})
include hends

omit hcut hx hbd in
/-- The ends of the bands in such a piece. -/
theorem mem_ends_unionBands {y : A.carrier} (hy : y ∈ piece C x) :
    i y ∈ (unionBands h F hi).ends ↔ y ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1} := by
  rw [ends_unionBands, h.2.2.2.2.1.mem_set_image, hends]
  constructor
  · rintro ⟨⟨s, t⟩, ht, rfl⟩
    exact ⟨(⟨s, hN s.2⟩, t), ht, rfl⟩
  · rintro ⟨⟨s, t⟩, ht, rfl⟩
    exact ⟨(⟨s, hxN s t ht hy⟩, t), ht, rfl⟩

/-- **A common model of the vertices** of a piece in the trees of a part and of the union. -/
theorem exists_isVertexModel_unionBands [ConnectedSpace A.carrier] [ConnectedSpace X.carrier]
    (hinjA : Canon.IsPi1Injective (piece C x)) {p₀ : A.carrier} {x₀ : X.carrier} (γ : Path p₀ x)
    (κ : Path x₀ (unionLeft h x))
    (hx' : unionLeft h x ∈ (bandCut (unionBands h F hi)).surfaceᶜ) :
    ∃ (εA : Piece (pieceBase hx) (pieceEnds C x) → Piece p₀ C.surfaceᶜ)
      (εX : Piece (pieceBase hx) (pieceEnds C x) → Piece x₀ (bandCut (unionBands h F hi)).surfaceᶜ),
      IsVertexModel (C.graph p₀) (Piece.of (cutSet_subset_compl C hx) (qmk γ)) (pieceHom hx γ) εA ∧
      IsVertexModel ((bandCut (unionBands h F hi)).graph x₀) (Piece.of hx' (qmk κ))
        ((peripheral (unionLeft h) (κ.trans (γ.map (unionLeft h).continuous).symm)).comp
          (pieceHom hx γ)) εX := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := secondCountableTopology_carrier A
  let F' := unionBands h F hi
  let f : C(↥(piece C x), X.carrier) := (unionLeft h).comp (inclusionMap (piece C x))
  have hP : range f = piece (bandCut F') (f (pieceBase hx)) := by
    rw [piece_bandCut]
    refine Eq.trans ?_ (piece_unionBands h hi hcut hx hbd hxN).symm
    exact (range_comp i Subtype.val).trans (congrArg _ Subtype.range_coe)
  have hfx : f (pieceBase hx) ∈ cutSet (bandCut F').collar := by
    have h1 : f (pieceBase hx) ∈ piece (bandCut F') (f (pieceBase hx)) := hP ▸ mem_range_self _
    exact connectedComponentIn_subset _ _ h1
  obtain ⟨εA, hA⟩ := exists_isVertexModel (f := inclusionMap (piece C x)) (y := pieceBase hx)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := A.carrier))
    IsEmbedding.subtypeVal hx Subtype.range_coe hinjA γ
  obtain ⟨εX, hX⟩ := exists_isVertexModel (f := f) (y := pieceBase hx)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier))
    ((isClosedEmbedding_unionLeft h).isEmbedding.comp .subtypeVal) hfx hP
    (fun a => by
      rw [show ⇑(FundamentalGroup.map f a) = FundamentalGroup.map (unionLeft h) _ ∘
        FundamentalGroup.map (inclusionMap (piece C x)) a from
        funext (Canon.fundamentalGroup_map_comp_apply (unionLeft h) _ a)]
      exact (hi _).comp (hinjA a)) κ
  have hE : f ⁻¹' ((bandCut F').collar '' {p | p.2 = 1 ∨ p.2 = -1}) = pieceEnds C x := by
    ext y
    rw [mem_preimage, ends_bandCut]
    exact mem_ends_unionBands h hi hxN hends y.2
  have key : peripheral f κ = (peripheral (unionLeft h)
      (κ.trans (γ.map (unionLeft h).continuous).symm)).comp (pieceHom hx γ) := by
    have h1 : κ.Homotopic ((κ.trans (γ.map (unionLeft h).continuous).symm).trans
        (γ.map (unionLeft h).continuous)) := Path.Homotopic.Quotient.eq.1 (by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl])
    refine MonoidHom.ext fun c => (DFunLike.congr_fun (peripheral_congr f h1) c).trans ?_
    exact (peripheral_peripheral (inclusionMap (piece C x)) (unionLeft h) (s := pieceBase hx)
      (κ.trans (γ.map (unionLeft h).continuous).symm) γ c).symm
  revert εX
  rw [hE, key]
  exact fun εX hX => ⟨εA, εX, hA, hX⟩

end UniversalPairing
