/-
A union of two three-manifolds, cut along bands in one of them.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.FlatUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BandTree

/-!
# Unions cut along bands in one of their parts

Let a closed three-manifold be the union of two manifolds `A` and `B` with the same boundary, and
cut it along bands in `A`.  One of its pieces is the union of `B` and of the pieces of `A` that meet
the boundary, and the other ones are pieces of `A`.

## Main definitions

* `UniversalPairing.unionBands`: the bands in the union.

## Main results

* `UniversalPairing.cut_unionBands`: the union cut along the bands.
* `UniversalPairing.injective_map_partialUnion`: the piece that contains `B` is injective on
  fundamental groups.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- A closed manifold is a manifold with empty boundary. -/
theorem isTopologicalManifoldWithBoundary_carrier (X : ClosedOrientedManifold 3) :
    Canon.IsTopologicalManifoldWithBoundary 3 X.carrier :=
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ <|
    eq_univ_of_forall fun x => ⟨chartAt _ x, mem_chart_source _ x⟩

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  (F : TopBandFamily A.carrier) (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))

theorem isClosedEmbedding_unionLeft : IsClosedEmbedding (unionLeft h) :=
  (unionLeft h).continuous.isClosedEmbedding h.2.2.2.2.1

/-- **The bands in a union** of two manifolds. -/
def unionBands : TopBandFamily X.carrier :=
  F.map (isTopologicalManifoldWithBoundary_carrier X) (unionLeft h)
    (isClosedEmbedding_unionLeft h).isEmbedding hi

/-- **A union cut along bands** in one of its parts. -/
theorem cut_unionBands : (unionBands h F hi).cut = i '' F.cut ∪ range j := by
  obtain ⟨-, -, -, -, hii, -, hcov, hmeet, -⟩ := id h
  have hmem : ∀ p, i p ∈ (unionBands h F hi).cut ↔ p ∈ F.cut := fun p => by
    refine not_congr ?_
    simp only [mem_iUnion]
    refine exists_congr fun k => ⟨?_, ?_⟩
    · rintro ⟨q, hq, e⟩
      exact ⟨q, hq, hii e⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  ext x
  constructor
  · intro hx
    rcases (hcov ▸ mem_univ x : x ∈ range i ∪ range j) with ⟨p, rfl⟩ | hj
    exacts [.inl ⟨p, (hmem p).1 hx, rfl⟩, .inr hj]
  · rintro (⟨p, hp, rfl⟩ | ⟨q, rfl⟩)
    · exact (hmem p).2 hp
    · intro hq
      obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 hq
      obtain ⟨s, hs, -⟩ := (hmeet _ _).1 e
      exact (hmem _).2 (hs ▸ boundaryInclusion_mem_cut A F s) (e ▸ hq)

/-- The piece of the union that contains `B`, as a part of the cut manifold. -/
theorem partialUnion_subset_cut :
    partialUnion h (boundaryPart A F) ⊆ (unionBands h F hi).cut := by
  rw [cut_unionBands]
  exact union_subset_union_left _ (image_mono (iUnion_subset fun s => F.piece_subset _))

/-- A path in the cut manifold that starts in the piece which contains `B` stays there. -/
theorem mem_partialUnion_of_path {x y : X.carrier} (η : Path x y)
    (hx : x ∈ partialUnion h (boundaryPart A F)) (hη : ∀ t, η t ∈ (unionBands h F hi).cut)
    (t : unitInterval) : η t ∈ partialUnion h (boundaryPart A F) := by
  obtain ⟨-, -, -, -, hii, -, -, hmeet, -⟩ := id h
  rw [cut_unionBands] at hη
  by_contra ht
  have hj : IsClosed (range j) := (isCompact_range (unionRight h).continuous).isClosed
  -- a connected part of the path in `A` that contains a point at the boundary
  have key : ∀ K : Set X.carrier, IsPreconnected K → K ⊆ i '' F.cut → η t ∈ K →
      ∀ p ∈ boundaryPart A F, i p ∉ K := fun K hK hKi htK p hp hpK => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hp
    have hK' : i '' (i ⁻¹' K) = K := image_preimage_eq_of_subset
      (hKi.trans (image_subset_range _ _))
    have hpre : IsPreconnected (i ⁻¹' K) :=
      (isClosedEmbedding_unionLeft h).isInducing.isPreconnected_image.1 (hK'.symm ▸ hK)
    have hsub : i ⁻¹' K ⊆ F.cut := fun q hq => by
      obtain ⟨q', hq', e⟩ := hKi hq
      exact hii e ▸ hq'
    obtain ⟨q, -, hq⟩ := hKi htK
    refine ht (.inl ⟨q, mem_iUnion.2 ⟨s, ?_⟩, hq⟩)
    rw [TopBandFamily.piece, connectedComponentIn_eq hs]
    exact hpre.subset_connectedComponentIn hpK hsub (hq.symm ▸ htK : i q ∈ K)
  let Z : Set unitInterval := Iic t ∩ η ⁻¹' range j
  have hZ : IsCompact Z := (isClosed_Iic.inter (hj.preimage η.continuous)).isCompact
  have hleft : ∀ u, η u ∉ range j → η u ∈ i '' F.cut := fun u hu => (hη u).resolve_right hu
  rcases Z.eq_empty_or_nonempty with hZ0 | hne
  · have hout : ∀ u ≤ t, η u ∉ range j := fun u hu h' => hZ0.le ⟨hu, h'⟩
    have h0 : η 0 ∈ partialUnion h (boundaryPart A F) := η.source.symm ▸ hx
    obtain ⟨p, hp, hp0⟩ := h0.resolve_right (hout 0 bot_le)
    refine key (η '' Icc 0 t) (isPreconnected_Icc.image _ η.continuous.continuousOn) ?_
      ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩ p hp ⟨0, ⟨le_rfl, bot_le⟩, hp0.symm⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hleft u (hout u hu.2)
  · obtain ⟨u, ⟨hut, hu⟩, hmax⟩ := hZ.exists_isGreatest hne
    have hlt : u < t := lt_of_le_of_ne hut fun e => ht (.inr (e ▸ hu))
    have hout : ∀ v ∈ Ioc u t, η v ∉ range j := fun v hv h' => hv.1.not_ge (hmax ⟨hv.2, h'⟩)
    have hcl : IsClosed (η ⁻¹' (i '' F.cut)) :=
      ((isClosedEmbedding_unionLeft h).isClosedMap _ F.isClosed_cut).preimage η.continuous
    have hsub : Icc u t ⊆ η ⁻¹' (i '' F.cut) := by
      rw [← closure_Ioc hlt.ne]
      exact closure_minimal (fun v hv => hleft v (hout v hv)) hcl
    obtain ⟨q, hq⟩ := hu
    obtain ⟨p, -, hp⟩ := hsub ⟨le_rfl, hut⟩
    obtain ⟨s, hs, -⟩ := (hmeet p q).1 (hp.trans hq.symm)
    refine key (η '' Icc u t) (isPreconnected_Icc.image _ η.continuous.continuousOn)
      (image_subset_iff.2 hsub) ⟨t, ⟨hut, le_rfl⟩, rfl⟩ p (mem_iUnion.2 ⟨s, ?_⟩)
      ⟨u, ⟨le_rfl, hut⟩, hp.symm⟩
    exact hs ▸ F.mem_piece (boundaryInclusion_mem_cut A F s)

include hi

/-- **The piece that contains `B` is injective on fundamental groups.** -/
theorem injective_map_partialUnion (c : partialUnion h (boundaryPart A F)) :
    Injective (FundamentalGroup.map (inclusionMap (partialUnion h (boundaryPart A F))) c) := by
  have hX := isTopologicalManifoldWithBoundary_carrier X
  have := hX.secondCountable
  let _ := hX.atlas
  let F' := unionBands h F hi
  have hsub := partialUnion_subset_cut h F hi
  have hc : c.1 ∈ F'.cut := hsub c.2
  have : ConnectedSpace (F'.piece c) :=
    isConnected_iff_connectedSpace.1 ⟨⟨c, F'.mem_piece hc⟩, F'.isPreconnected_piece c⟩
  have : PathConnectedSpace (F'.piece c) := (TopManifold.IsTopologicalManifold.ofOther
    (F'.isTopologicalManifoldWithBoundary_piece hc)).pathConnectedSpace
  -- the piece lies in the partial union
  have hpiece : F'.piece c ⊆ partialUnion h (boundaryPart A F) := fun z hz => by
    let η := (PathConnectedSpace.somePath (⟨c, F'.mem_piece hc⟩ : F'.piece c) ⟨z, hz⟩).map
      continuous_subtype_val
    have h1 := mem_partialUnion_of_path h F hi η c.2
      (fun t => F'.piece_subset _ (Subtype.coe_prop _)) 1
    rwa [η.target] at h1
  refine (injective_iff_map_eq_one _).2 fun l hl => ?_
  obtain ⟨γ : Path c c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  have hγ : ∀ t, (γ t : X.carrier) ∈ F'.piece c := fun t =>
    (isPreconnected_range (γ.map continuous_subtype_val).continuous).subset_connectedComponentIn
      ⟨0, (γ.map continuous_subtype_val).source⟩
      (range_subset_iff.2 fun t => hsub (γ t).2) ⟨t, rfl⟩
  let γ' : Path (⟨c, F'.mem_piece hc⟩ : F'.piece c) ⟨c, F'.mem_piece hc⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have h1 : FundamentalGroup.fromPath (.mk γ') = 1 :=
    F'.isPi1Injective_piece _ ⟨c, F'.mem_piece hc⟩ (hl.trans (map_one _).symm)
  exact (congrArg (FundamentalGroup.map ⟨inclusion hpiece, continuous_inclusion hpiece⟩ _)
    h1).trans (map_one _)

end UniversalPairing
