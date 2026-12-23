/-
The common part of the unions of two manifolds with a third one.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.AgreeingMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.OuterSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamTies
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Frontier
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# The common part of two unions

Three manifolds `A`, `A'` and `B` have the same boundary, and the pieces of `A` and `A'` at the
boundary have corresponding path classes.  Then the unions of `A` and `A'` with `B` have a common
part: the fundamental group of the union of `B` and of the pieces at the boundary.  It is the
stabiliser of a vertex of a tree for both unions, and flat bundles that agree on `B` and on the
pieces at the boundary have the same holonomy on it.

## Main definitions

* `UniversalPairing.partialHom`: the group of the common part in the group of a union.

## Main results

* `UniversalPairing.exists_isVertexMap_partialUnion`: the tree of one union.
* `UniversalPairing.exists_exchange_partialUnion`: the isomorphism of the common parts.
* `UniversalPairing.exists_commonPart`: the common part.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open LowDimensionalTopology.Chambers FieldTheoryResults.UniversalPairing
open Canon (Piece)
open Path.Homotopic.Quotient renaming mk → qmk

open scoped Manifold

noncomputable section

namespace UniversalPairing

section BoundaryPart

variable {S : ClosedOrientedManifold 2} (A : SigmaManifold S) (F : TopBandFamily A.carrier)

/-- A piece that meets the boundary contains a neighbourhood of it. -/
theorem piece_mem_nhds (s : S.carrier) :
    F.piece (boundaryInclusion A s) ∈ 𝓝 (boundaryInclusion A s) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  let K : Set A.carrier := ⋃ i, F.band i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (F.isOpenEmbedding i).continuous).isClosed
  have hs : boundaryInclusion A s ∈ Kᶜ := fun h => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    have h := F.range_subset_interior i ⟨p, hp⟩
    rw [TopManifold.other_manifoldInterior_eq_modelInterior] at h
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3)).notMem_of_mem_left h
      (A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self s)
  refine Filter.mem_of_superset ((hK.isOpen_compl.connectedComponentIn).mem_nhds
    (mem_connectedComponentIn hs)) (connectedComponentIn_mono _ (compl_subset_compl.2 ?_))
  exact iUnion_mono fun i => image_mono fun p hp => ⟨mem_univ _, Ioo_subset_Icc_self hp⟩

/-- The union of the pieces that meet the boundary is closed. -/
theorem isClosed_boundaryPart : IsClosed (boundaryPart A F) := by
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun s : S.carrier => boundaryInclusion A ⁻¹' F.piece (boundaryInclusion A s))
    fun s _ => (boundaryInclusion A).continuous.continuousAt (piece_mem_nhds A F s)
  have h : boundaryPart A F = ⋃ s ∈ t, F.piece (boundaryInclusion A s) := by
    refine subset_antisymm (iUnion_subset fun s => ?_)
      (iUnion₂_subset fun s _ => subset_iUnion (fun s => F.piece (boundaryInclusion A s)) s)
    obtain ⟨r, hr, hs⟩ := mem_iUnion₂.1 (ht (mem_univ s))
    exact subset_trans (connectedComponentIn_eq hs).ge
      (subset_biUnion_of_mem (u := fun s => F.piece (boundaryInclusion A s)) hr)
  rw [h]
  exact t.finite_toSet.isClosed_biUnion fun s _ =>
    F.isClosed_piece (boundaryInclusion_mem_cut A F s)

/-- Every point of the pieces that meet the boundary is joined to the boundary. -/
theorem exists_joined_boundaryPart (o : boundaryPart A F) :
    ∃ s, Joined (boundaryPartMap A F s) o := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 o.2
  have hc := boundaryInclusion_mem_cut A F s
  have : ConnectedSpace (F.piece (boundaryInclusion A s)) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, F.mem_piece hc⟩, F.isPreconnected_piece _⟩
  have := (isTopologicalManifold_piece A hc).pathConnectedSpace
  obtain ⟨γ⟩ := PathConnectedSpace.joined
    (⟨_, F.mem_piece hc⟩ : F.piece (boundaryInclusion A s)) ⟨o, hs⟩
  exact ⟨s, ⟨γ.map (continuous_inclusion (subset_iUnion
    (fun s => F.piece (boundaryInclusion A s)) s))⟩⟩

end BoundaryPart

variable {S : ClosedOrientedManifold 2} {A A' B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {a' : EuclideanHalfSpace 1 × S.carrier → A'.carrier}
  {b b' : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X X' : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} {i' : A'.carrier → X'.carrier}
  {j' : B.carrier → X'.carrier} (h : A.IsUnionAlong B a b X i j)
  (h' : A'.IsUnionAlong B a' b' X' i' j') {F : TopBandFamily A.carrier}
  {F' : TopBandFamily A'.carrier}

/-- The union of `B` and of the pieces of `A` at the boundary is path connected. -/
theorem pathConnectedSpace_partialUnion [ConnectedSpace B.carrier] :
    PathConnectedSpace (partialUnion h (boundaryPart A F)) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have b₀ : B.carrier := Classical.arbitrary _
  have hB : ∀ q, Joined (partialRight h (boundaryPart A F) b₀) (partialRight h _ q) := fun q =>
    ⟨(PathConnectedSpace.somePath b₀ q).map (partialRight h _).continuous⟩
  have key : ∀ c, Joined (partialRight h (boundaryPart A F) b₀) c := by
    rintro ⟨_, ⟨o, ho, rfl⟩ | ⟨q, rfl⟩⟩
    · obtain ⟨s, ⟨γ⟩⟩ := exists_joined_boundaryPart A F ⟨o, ho⟩
      refine (hB (boundaryInclusion B s)).trans ⟨(γ.map (partialLeft h _).continuous).cast ?_ rfl⟩
      exact Subtype.ext ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩).symm
    · exact hB q
  exact ⟨⟨partialRight h _ b₀⟩, fun c d => (key c).symm.trans (key d)⟩

/-- **The group of the union of `B` and of the pieces of `A` at the boundary** is the stabiliser of
a vertex of a tree. -/
theorem exists_isVertexMap_partialUnion [ConnectedSpace X.carrier]
    (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    (c : partialUnion h (boundaryPart A F)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier c.1) V) (T : SimpleGraph V) (v : V),
      IsVertexMap (G := FundamentalGroup X.carrier c.1) T v
        (FundamentalGroup.map (inclusionMap (partialUnion h (boundaryPart A F))) c) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_homotopic
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 3) X.carrier)
  obtain ⟨C, hC, hT⟩ := exists_tree_middle (unionBands h F hi) hloc c.1
  have hedge : ∀ ⦃u w⦄, (C.graph c.1).Adj u w → IsTorusGroup
      (stabilizer (FundamentalGroup X.carrier c.1) u ⊓ stabilizer _ w) := fun u w huw =>
    (hT huw).elim isTorusGroup_of_mulEquiv
  have hsub : partialUnion h (boundaryPart A F) ⊆ cutSet C.collar :=
    hC ▸ partialUnion_subset_cut h F hi
  refine ⟨_, inferInstance, C.graph c.1,
    Piece.ofSubset (cutSet_subset_compl C) (Piece.of (hsub c.2) (qmk (.refl c.1))),
    ⟨⟨C.isTree_graph hloc, C.preservesAdj, fun u w huw g k hg hg' hk hk' =>
      (hedge huw).commute ⟨hg, hg'⟩ ⟨hk, hk'⟩⟩, fun u w huw => (hedge huw).not_isCyclic,
      injective_map_partialUnion h F hi c, ?_⟩⟩
  have h1 : peripheral (inclusionMap (partialUnion h (boundaryPart A F))) (s := c) (.refl c.1) =
      FundamentalGroup.map (inclusionMap _) c := MonoidHom.ext fun l =>
    congrArg (fun e : FundamentalGroup X.carrier c.1 ≃* FundamentalGroup X.carrier c.1 =>
      e.symm (FundamentalGroup.map (inclusionMap _) c l)) (mulEquivOfPath_refl c.1)
  rw [← h1]
  refine (range_peripheral_eq_stabilizer hsub
    (fun η hx hη => mem_partialUnion_of_path h F hi η hx (hC ▸ hη)) c.2 _).trans
    (Subgroup.ext fun g => ?_)
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Piece.ofSubset_smul,
    (ofSubset_cutSet_injective C c.1).eq_iff]

/-- Flat bundles on the union of `B` and of the pieces of `A` at the boundary are pairs. -/
theorem isFlatUnion_boundaryPart (F : TopBandFamily A.carrier) :
    IsFlatUnion (boundaryPartMap A F) (boundaryInclusion B) (partialLeft h (boundaryPart A F))
      (partialRight h (boundaryPart A F)) :=
  isFlatUnion_partialUnion h (isClosed_boundaryPart A F) fun s =>
    Filter.mem_of_superset (piece_mem_nhds A F s)
      (subset_iUnion (fun s => F.piece (boundaryInclusion A s)) s)

/-- The group of the union of `B` and of the pieces of `A` at the boundary, in that of the union of
`A` and `B`. -/
def partialHom (F : TopBandFamily A.carrier) (c : B.carrier) :
    FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c) →*
      FundamentalGroup X.carrier (unionRight h c) :=
  FundamentalGroup.map (inclusionMap _) _

/-- **The exchange of `A` for `A'`** in the union of `B` and of the pieces at the boundary, with its
values on these pieces. -/
theorem exists_exchange_partialUnion [ConnectedSpace B.carrier]
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap A' F')) (c : B.carrier) :
    ∃ ξ : FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c) ≃*
        FundamentalGroup (partialUnion h' (boundaryPart A' F')) (partialRight h' _ c),
      (∀ l, ξ (FundamentalGroup.map (partialRight h _) c l) =
        FundamentalGroup.map (partialRight h' _) c l) ∧
      (∀ {G : Type} [Group G] (ρ : PathTransport (partialUnion h (boundaryPart A F)) G)
        (ρ' : PathTransport (partialUnion h' (boundaryPart A' F')) G),
        ρ.comap (partialRight h _) = ρ'.comap (partialRight h' _) →
          φ.SameMark (ρ.comap (partialLeft h _)) (ρ'.comap (partialLeft h' _)) →
            ∀ x, ρ.holonomyHom _ x = ρ'.holonomyHom _ (ξ x)) ∧
      ∀ {s} (β : Path c (boundaryInclusion B s)) d,
        ξ (peripheral (partialLeft h _) ((isFlatUnion_boundaryPart h F).seamPath β) d) =
          peripheral (partialLeft h' _) ((isFlatUnion_boundaryPart h' F').seamPath β)
            (φ.groupEquiv s d) := by
  have := pathConnectedSpace_partialUnion h (F := F)
  have := pathConnectedSpace_partialUnion h' (F := F')
  have hσ : ∀ (A : SigmaManifold S) (F : TopBandFamily A.carrier),
      Injective (boundaryPartMap A F) := fun A F s t hst =>
    A.isBoundary_boundaryMap.2.1.injective (congrArg Subtype.val hst)
  exact IsFlatUnion.exists_exchange_arcs φ (isFlatUnion_boundaryPart h F)
    (isFlatUnion_boundaryPart h' F') (hσ A F) (hσ A' F') (exists_joined_boundaryPart A F)
    (exists_joined_boundaryPart A' F') c

/-- **The common part of two unions** that belongs to an exchange. -/
theorem commonPart_of_exchange [ConnectedSpace X.carrier] [ConnectedSpace X'.carrier]
    (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    (hi' : ∀ p, Injective (FundamentalGroup.map (unionLeft h') p))
    {φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap A' F')} {c : B.carrier}
    {ξ : FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c) ≃*
      FundamentalGroup (partialUnion h' (boundaryPart A' F')) (partialRight h' _ c)}
    (hξ : ∀ l, ξ (FundamentalGroup.map (partialRight h _) c l) =
      FundamentalGroup.map (partialRight h' _) c l)
    (hρ : ∀ {G : Type} [Group G] (ρ : PathTransport (partialUnion h (boundaryPart A F)) G)
      (ρ' : PathTransport (partialUnion h' (boundaryPart A' F')) G),
      ρ.comap (partialRight h _) = ρ'.comap (partialRight h' _) →
        φ.SameMark (ρ.comap (partialLeft h _)) (ρ'.comap (partialLeft h' _)) →
          ∀ x, ρ.holonomyHom _ x = ρ'.holonomyHom _ (ξ x)) :
    (partialHom h F c).comp (FundamentalGroup.map (partialRight h _) c) =
        FundamentalGroup.map (unionRight h) c ∧
      ((partialHom h' F' c).comp ξ.toMonoidHom).comp (FundamentalGroup.map (partialRight h _) c) =
        FundamentalGroup.map (unionRight h') c ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (unionRight h c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v (partialHom h F c)) ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (unionRight h' c)) V)
        (T : SimpleGraph V) (v : V),
          IsVertexMap T v ((partialHom h' F' c).comp ξ.toMonoidHom)) ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport X.carrier G) (ρ' : PathTransport X'.carrier G),
        ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
        φ.SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap (boundaryPart A F)))
          ((ρ'.comap (unionLeft h')).comap (inclusionMap (boundaryPart A' F'))) →
        ∀ x, ρ.holonomyHom _ (partialHom h F c x) =
          ρ'.holonomyHom _ ((partialHom h' F' c).comp ξ.toMonoidHom x) := by
  obtain ⟨V', act', T', v', hf'⟩ := exists_isVertexMap_partialUnion h' (F := F') hi'
    (partialRight h' _ c)
  let _ : MulAction (FundamentalGroup X'.carrier (unionRight h' c)) V' := act'
  have hρf : ∀ {A B : SigmaManifold S} {a b} {X : ClosedOrientedManifold 3} {i j}
      (h : A.IsUnionAlong B a b X i j) (F : TopBandFamily A.carrier) (c : B.carrier) {G : Type}
      [Group G] (ρ : PathTransport X.carrier G) x, ρ.holonomyHom _ (partialHom h F c x) =
        (ρ.comap (inclusionMap _)).holonomyHom _ x := fun h F c G _ ρ x => by
    induction x using Quotient.inductionOn with
    | _ γ => rfl
  have hk : ∀ {A B : SigmaManifold S} {a b} {X : ClosedOrientedManifold 3} {i j}
      (h : A.IsUnionAlong B a b X i j) (F : TopBandFamily A.carrier) (c : B.carrier) l,
      partialHom h F c (FundamentalGroup.map (partialRight h _) c l) =
        FundamentalGroup.map (unionRight h) c l := fun h F c l => by
    induction l using Quotient.inductionOn with
    | _ γ => rfl
  refine ⟨MonoidHom.ext (hk h F c), MonoidHom.ext fun l =>
    (congrArg (partialHom h' F' c) (hξ l)).trans (hk h' F' c l),
    exists_isVertexMap_partialUnion h hi (partialRight h _ c),
    ⟨V', act', T', v', hf'.toIsCommutativeTree, hf'.not_isCyclic, hf'.injective.comp ξ.injective,
      ?_⟩, fun ρ ρ' h1 h2 x => (hρf h F c ρ x).trans ((hρ _ _ h1 h2 x).trans
        (hρf h' F' c ρ' _).symm)⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 ξ.surjective, ← MonoidHom.range_eq_map]
  exact hf'.range_eq

/-- **The common part of two unions** with the same second part `B`, when the pieces of the first
parts at the boundary have corresponding path classes.  It contains the groups of these pieces. -/
theorem exists_commonPart_arcs [ConnectedSpace B.carrier] [ConnectedSpace X.carrier]
    [ConnectedSpace X'.carrier] (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    (hi' : ∀ p, Injective (FundamentalGroup.map (unionLeft h') p))
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap A' F')) (c : B.carrier) :
    ∃ (H : Type) (_ : Group H) (k : FundamentalGroup B.carrier c →* H)
      (f : H →* FundamentalGroup X.carrier (unionRight h c))
      (f' : H →* FundamentalGroup X'.carrier (unionRight h' c)),
      f.comp k = FundamentalGroup.map (unionRight h) c ∧
      f'.comp k = FundamentalGroup.map (unionRight h') c ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (unionRight h c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f) ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (unionRight h' c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f') ∧
      (∀ {G : Type} [Group G] (ρ : PathTransport X.carrier G) (ρ' : PathTransport X'.carrier G),
        ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
        φ.SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap (boundaryPart A F)))
          ((ρ'.comap (unionLeft h')).comap (inclusionMap (boundaryPart A' F'))) →
        ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x)) ∧
      ∀ {s} (β : Path c (boundaryInclusion B s)) d, ∃ x, f x = peripheral
          ((unionLeft h).comp (inclusionMap (boundaryPart A F))) (s := boundaryPartMap A F s)
            ((β.map (unionRight h).continuous).cast rfl (unionLeft_boundaryInclusion h s)) d ∧
        f' x = peripheral ((unionLeft h').comp (inclusionMap (boundaryPart A' F')))
          (s := boundaryPartMap A' F' s)
            ((β.map (unionRight h').continuous).cast rfl (unionLeft_boundaryInclusion h' s))
              (φ.groupEquiv s d) := by
  obtain ⟨ξ, hξ, hρ, harc⟩ := exists_exchange_partialUnion h h' φ c
  obtain ⟨h1, h2, h3, h4, h5⟩ := commonPart_of_exchange h h' hi hi' hξ hρ
  refine ⟨_, inferInstance, _, _, _, h1, h2, h3, h4, h5, fun {s} β d => ?_⟩
  have e := (congrArg (partialHom h' F' c) (harc β d)).trans
    (map_peripheral (partialLeft h' _) (inclusionMap _)
      ((isFlatUnion_boundaryPart h' F').seamPath β) _)
  exact ⟨_, map_peripheral (partialLeft h _) (inclusionMap _)
    ((isFlatUnion_boundaryPart h F).seamPath β) d, e⟩

/-- **The common part of two unions** with the same second part `B`, when the pieces of the first
parts at the boundary have corresponding path classes. -/
theorem exists_commonPart [ConnectedSpace B.carrier] [ConnectedSpace X.carrier]
    [ConnectedSpace X'.carrier] (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    (hi' : ∀ p, Injective (FundamentalGroup.map (unionLeft h') p))
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap A' F')) (c : B.carrier) :
    ∃ (H : Type) (_ : Group H) (k : FundamentalGroup B.carrier c →* H)
      (f : H →* FundamentalGroup X.carrier (unionRight h c))
      (f' : H →* FundamentalGroup X'.carrier (unionRight h' c)),
      f.comp k = FundamentalGroup.map (unionRight h) c ∧
      f'.comp k = FundamentalGroup.map (unionRight h') c ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (unionRight h c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f) ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (unionRight h' c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f') ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport X.carrier G) (ρ' : PathTransport X'.carrier G),
        ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
        φ.SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap (boundaryPart A F)))
          ((ρ'.comap (unionLeft h')).comap (inclusionMap (boundaryPart A' F'))) →
        ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x) := by
  obtain ⟨H, _, k, f, f', hk, hk', hf, hf', h1, -⟩ := exists_commonPart_arcs h h' hi hi' φ c
  exact ⟨H, _, k, f, f', hk, hk', hf, hf', h1⟩

end UniversalPairing
