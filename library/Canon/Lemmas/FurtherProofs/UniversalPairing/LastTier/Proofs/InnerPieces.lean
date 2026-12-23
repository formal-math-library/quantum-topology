/-
The pieces of a three-manifold off its boundary, in a union with a second manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.TorusBands
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SolidKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side

/-!
# Inner pieces in a union

Let a closed three-manifold be the union of two manifolds `A` and `B` with the same boundary, and
cut `A` along tori.  The pieces of `A` that do not meet the boundary are pieces of the union, with
the same groups.  So the groups of the hyperbolic pieces of `A` off the boundary are solid pieces of
the group of the union.

## Main results

* `UniversalPairing.stabilizer_unionBands`: the groups of the pieces off the boundary.
* `UniversalPairing.IsTorusSide.isSolidPiece_map`: the groups of the hyperbolic ones.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open LowDimensionalTopology.Chambers FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

open scoped Manifold

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B α β X i j)
  {a : A.carrier}

section Piece

variable {F : TopBandFamily A.carrier} (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
  {p : A.carrier} (hp : p ∈ F.cut) (hpS : ∀ s, boundaryInclusion A s ∉ F.piece p)

include hp hpS in
/-- A path in the cut union that starts in a piece of `A` off the boundary stays there. -/
theorem apply_mem_image_piece {x : X.carrier} (η : Path (i p) x)
    (hη : ∀ t, η t ∈ (unionBands h F hi).cut) (t : unitInterval) : η t ∈ i '' F.piece p := by
  have := secondCountableTopology_carrier A
  have hemb := isClosedEmbedding_unionLeft h
  obtain ⟨-, -, -, -, hii, -, -, hmeet, -⟩ := id h
  obtain ⟨c, hc, -, hcut, -, -⟩ := F.exists_collar
  obtain ⟨O, hO, hOp⟩ := exists_isOpen_inter_cut F.isCompact_middle hc (hcut.symm ▸ hp)
  have hOp' : O ∩ F.cut = F.piece p := by rw [TopBandFamily.piece, ← hcut]; exact hOp
  rw [cut_unionBands] at hη
  have hcompl : (η ⁻¹' (i '' F.piece p))ᶜ = η ⁻¹' (i '' (F.cut ∩ Oᶜ) ∪ range j) := by
    ext u
    constructor
    · intro hu
      refine (hη u).imp_left ?_
      rintro ⟨q, hq, hqu⟩
      exact ⟨q, ⟨hq, fun hqO => hu ⟨q, hOp'.subset ⟨hqO, hq⟩, hqu⟩⟩, hqu⟩
    · rintro (⟨q, hq, hqu⟩ | ⟨r, hr⟩) ⟨q', hq', hqu'⟩
      · exact hq.2 (hii (hqu.trans hqu'.symm) ▸ (hOp'.superset hq').1)
      · obtain ⟨s, hs, -⟩ := (hmeet q' r).1 (hqu'.trans hr.symm)
        exact hpS s (hs ▸ hq' : A.boundaryMap s ∈ F.piece p)
  have hcl : IsClopen (η ⁻¹' (i '' F.piece p)) :=
    ⟨(hemb.isClosedMap _ (F.isClosed_piece hp)).preimage η.continuous, isClosed_compl_iff.1 <|
      hcompl ▸ ((hemb.isClosedMap _ (F.isClosed_cut.inter hO.isClosed_compl)).union
        (isCompact_range (unionRight h).continuous).isClosed).preimage η.continuous⟩
  exact (hcl.eq_univ ⟨0, p, F.mem_piece hp, η.source.symm⟩).ge (mem_univ t)

include hp in
/-- The points of the cut manifold `A` lie in the cut union. -/
theorem unionLeft_mem_cut : unionLeft h p ∈ (unionBands h F hi).cut :=
  (cut_unionBands h F hi).ge (.inl (mem_image_of_mem i hp))

include hpS in
/-- **The pieces off the boundary** have the same groups in the union. -/
theorem stabilizer_unionBands (γ : Path a p) :
    stabilizer (FundamentalGroup X.carrier (unionLeft h a))
        (Piece.of (unionLeft_mem_cut h hi hp) (qmk (γ.map (unionLeft h).continuous))) =
      (stabilizer (FundamentalGroup A.carrier a) (Piece.of hp (qmk γ))).map
        (FundamentalGroup.map (unionLeft h) a) := by
  have hc := (unionLeft h).continuous
  have hemb := isClosedEmbedding_unionLeft h
  have hl : ∀ η : Path p p, FundamentalGroup.map (unionLeft h) a
      (FundamentalGroup.fromPath (qmk (γ.trans (η.trans γ.symm)))) =
        FundamentalGroup.fromPath (qmk ((γ.map hc).trans ((η.map hc).trans (γ.map hc).symm))) :=
    fun η => by
      refine congrArg (FundamentalGroup.fromPath ∘ qmk) (?_ : (γ.trans (η.trans γ.symm)).map hc = _)
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
  ext l
  rw [mem_stabilizer_iff, smul_of_eq_of_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨η, hη, rfl⟩
    have hη' := apply_mem_image_piece h hi hp hpS η hη
    let e := hemb.isEmbedding.toHomeomorph
    have he : ∀ x, unionLeft h (e.symm x) = x := fun x =>
      congrArg Subtype.val (e.apply_symm_apply x)
    let η' : Path p p :=
      { toFun t := e.symm ⟨η t, image_subset_range _ _ (hη' t)⟩
        continuous_toFun := by fun_prop
        source' := hemb.injective ((he _).trans η.source)
        target' := hemb.injective ((he _).trans η.target) }
    refine ⟨_, (smul_of_eq_of_iff hp hp γ γ _).2 ⟨η', fun t => ?_, rfl⟩, (hl η').trans ?_⟩
    · obtain ⟨q, hq, hqt⟩ := hη' t
      have hq' : q = η' t := hemb.injective (hqt.trans (he ⟨η t, _⟩).symm)
      exact hq' ▸ F.piece_subset p hq
    · rw [show η'.map hc = η from Path.ext (funext fun t => he _)]
  · rintro ⟨l, hl', rfl⟩
    obtain ⟨η, hη, rfl⟩ := (smul_of_eq_of_iff hp hp γ γ l).1 hl'
    exact ⟨η.map hc, fun t => unionLeft_mem_cut h hi (hη t), hl η⟩

end Piece

variable {C : TwoSidedCut A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))} [ConnectedSpace A.carrier] [Nonempty S.carrier]

/-- The group of a hyperbolic piece off the boundary is the group of such a piece of a family of
bands. -/
theorem IsTorusSide.exists_stabilizer_eq (hA : IsTorusSide C g)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ hA.inner)
    (hl : IsLatticeVertex (FundamentalGroup A.carrier a) hA.tree v) :
    ∃ (F : TopBandFamily A.carrier) (p : A.carrier) (hp : p ∈ F.cut) (γ : Path a p),
      (∀ t, boundaryInclusion A t ∉ F.piece p) ∧ stabilizer (FundamentalGroup A.carrier a) v =
        stabilizer (FundamentalGroup A.carrier a) (Piece.of hp (qmk γ)) := by
  have := secondCountableTopology_carrier A
  have hint := hA.range_subset_interior
  have hXt : Canon.IsTopologicalManifoldWithBoundary 3 A.carrier :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have := hXt.locallyPathConnectedSpace
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨𝒯, h𝒯, -, hC⟩ := hA.isLeastCut
  obtain ⟨F₀, hF₀, -⟩ := exists_topBandFamily_of_collar h𝒯 hC hint
  obtain ⟨F, -, -, hF, hcol, -⟩ := exists_torusBands A hA.injective_map F₀
  have hFC : F.cut ⊆ C.surfaceᶜ := (hF.trans hF₀.subset).trans (cutSet_subset_compl C)
  obtain ⟨T, hT⟩ := exists_isCommutativeTree F
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) A.carrier) a
  have hu := hl.isUnsplit
  obtain ⟨u, hvu, -⟩ := hu.existsUnique_le_stabilizer hT
  have hle : stabilizer (FundamentalGroup A.carrier a) u ≤ stabilizer _
      (.inl (Piece.ofSubset hFC u) : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :=
    fun x hx => congrArg Sum.inl ((Piece.ofSubset_smul hFC x u).symm.trans (congrArg _ hx))
  have hvw : v = .inl (Piece.ofSubset hFC u) :=
    (hu.existsUnique_le_stabilizer hA.isTorusTree.isCommutativeTree).unique le_rfl (hvu.trans hle)
  have hstab := hvu.antisymm (hle.trans (congrArg (stabilizer _) hvw).ge)
  obtain ⟨p, hp, q, rfl⟩ := u.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  refine ⟨F, p, hp, γ, fun t ht => ?_, hstab⟩
  -- an arc in the piece to the boundary
  have : ConnectedSpace (F.piece p) :=
    isConnected_iff_connectedSpace.1 ⟨⟨p, F.mem_piece hp⟩, F.isPreconnected_piece p⟩
  have : PathConnectedSpace (F.piece p) := (TopManifold.IsTopologicalManifold.ofOther
    (F.isTopologicalManifoldWithBoundary_piece hp)).pathConnectedSpace
  let l : Path p (boundaryInclusion A t) := (PathConnectedSpace.somePath
    (⟨p, F.mem_piece hp⟩ : F.piece p) ⟨_, ht⟩).map continuous_subtype_val
  have hut : Piece.of hp (qmk γ) = Piece.of (F.piece_subset p ht) (qmk (γ.trans l)) :=
    (Piece.of_trans _ _ _ _ fun r => F.piece_subset p (Subtype.coe_prop _)).symm
  rw [hut] at hvw hstab
  by_cases htt : boundaryInclusion A t ∈ torusBoundary A.carrier
  · -- a torus of the boundary has a collar
    have hadj : hA.tree.Adj (.inr (Piece.of htt (qmk (γ.trans l)))) v := torusTree_adj_inr.2 hvw
    have hfix : ∀ x ∈ stabilizer (FundamentalGroup A.carrier a) v,
        x • Piece.of htt (qmk (γ.trans l)) = Piece.of htt (qmk (γ.trans l)) := fun x hx => by
      rw [hstab] at hx
      obtain ⟨η, hη, rfl⟩ := (smul_of_eq_of_iff _ _ _ _ x).1 hx
      have hη' : ∀ r, η r ∈ boundaryPart A F := fun r => mem_iUnion.2 ⟨t,
        (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
          (range_subset_iff.2 hη) ⟨r, rfl⟩⟩
      let η' : Path (boundaryPartMap A F t) (boundaryPartMap A F t) :=
        ⟨⟨fun r => ⟨η r, hη' r⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩
      obtain ⟨β, hβ⟩ := hcol t t (fun h => not_isEmpty_iff.2
        (boundaryInclusion_mem_torusBoundary_iff.1 htt)
          (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (ConnectedComponents.mk t)) ▸ h))
        (pathArrow η')
      have hβη : (β.map (boundaryInclusion A).continuous).Homotopic η :=
        (Path.Homotopic.Quotient.eq.1 hβ).map (inclusionMap (boundaryPart A F))
      exact (smul_of_eq_of_iff htt htt _ _ _).2 ⟨β.map (boundaryInclusion A).continuous,
        apply_mem_torusBoundary (range_boundaryMap A) β htt,
        congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
          (.hcomp (.refl _) (hβη.symm.hcomp (.refl _))))⟩
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hu.exists_not_commute
    exact hxy (Subtype.ext (hA.isTorusTree.isCommutativeTree.commute hadj x y
      (congrArg Sum.inr (hfix x hx)) hx (congrArg Sum.inr (hfix y hy)) hy))
  · have h1 := hA.boundaryVertex_mem (hFC (F.piece_subset p ht)) (γ.trans l)
    rw [boundaryVertex_of_notMem _ htt] at h1
    exact hv.1 (hvw ▸ h1)

/-- **Hyperbolic pieces off the boundary** have solid groups in the union. -/
theorem IsTorusSide.isSolidPiece_map [ConnectedSpace X.carrier] (hA : IsTorusSide C g)
    (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ hA.inner)
    (hl : IsLatticeVertex (FundamentalGroup A.carrier a) hA.tree v) :
    IsSolidPiece ((stabilizer (FundamentalGroup A.carrier a) v).map
      (FundamentalGroup.map (unionLeft h) a)) := by
  obtain ⟨F, p, hp, γ, hpS, hstab⟩ := hA.exists_stabilizer_eq hv hl
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨T, hT⟩ := exists_isCommutativeTree (unionBands h F hi)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 3) X.carrier) (unionLeft h a)
  refine ⟨?_, (forall_isFibreOf_map_iff (hi a)).2 fun t => hl.eq_one_of_isFibreOf⟩
  have hu := (isUnsplit_map_iff (hi a)).2 hl.isUnsplit
  rw [hstab, ← stabilizer_unionBands h hi hp hpS γ] at hu ⊢
  exact hu.isRigidPiece_stabilizer hT

end UniversalPairing
