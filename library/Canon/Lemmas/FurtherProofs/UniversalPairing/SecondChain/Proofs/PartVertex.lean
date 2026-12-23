/-
The vertex of the part of a union that contains its second part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CommonPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.UnionPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SubCutEnds

/-!
# The piece of a union that contains the second part

Let a closed three-manifold be the union of two manifolds `A` and `B`, and cut it along bands in
`A`.  The piece that contains `B` is a vertex of the tree of these bands.  The edges at this vertex
are the subgroups that belong to the ends of the bands in the pieces of `A` at the boundary.

## Main definitions

* `UniversalPairing.partVertex`: the vertex.

## Main results

* `UniversalPairing.range_partialHom`: its stabiliser.
* `UniversalPairing.edgeSubgroups_partVertex`: the edges there.
-/

open BordismB Function LowDimensionalTopology.Chambers MulAction NormalSurfaces.TorusUniqueness Set Topology
open FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- The subgroups that belong to an embedded space are those of its image. -/
theorem arcSubgroups_eq_range {E P : Type} [TopologicalSpace E] [TopologicalSpace P] {e : C(E, P)}
    (he : IsEmbedding e) (c : P) : arcSubgroups e c = arcSubgroups (inclusionMap (range e)) c := by
  have key : ∀ z (γ : Path c (e z)), (peripheral e γ).range =
      (peripheral (inclusionMap (range e)) (s := ⟨e z, z, rfl⟩) γ).range := fun z γ => by
    have h1 : ∀ g, peripheral e γ g = peripheral (inclusionMap (range e)) (s := ⟨e z, z, rfl⟩) γ
        (FundamentalGroup.map (he.toHomeomorph : C(E, range e)) z g) := fun g => by
      induction g using Quotient.inductionOn with
      | _ l => rfl
    refine Subgroup.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, (h1 g).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective he.toHomeomorph z).2 g
      exact ⟨g, h1 g⟩
  ext D
  constructor
  · rintro ⟨z, γ, rfl⟩
    exact ⟨⟨e z, z, rfl⟩, γ, key z γ⟩
  · rintro ⟨⟨_, z, rfl⟩, γ, rfl⟩
    exact ⟨z, γ, (key z γ).symm⟩

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  (F : TopBandFamily A.carrier) (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))

/-- The union of `B` and of the pieces of `A` at the boundary is one piece of the union. -/
theorem piece_eq_partialUnion [ConnectedSpace B.carrier] (c : partialUnion h (boundaryPart A F)) :
    (unionBands h F hi).piece c = partialUnion h (boundaryPart A F) := by
  have hX := isTopologicalManifoldWithBoundary_carrier X
  have := hX.secondCountable
  let _ := hX.atlas
  let F' := unionBands h F hi
  have hsub := partialUnion_subset_cut h F hi
  refine subset_antisymm (fun z hz => ?_) ?_
  · have hc : c.1 ∈ F'.cut := hsub c.2
    have : ConnectedSpace (F'.piece c) :=
      isConnected_iff_connectedSpace.1 ⟨⟨c, F'.mem_piece hc⟩, F'.isPreconnected_piece c⟩
    have : PathConnectedSpace (F'.piece c) := (TopManifold.IsTopologicalManifold.ofOther
      (F'.isTopologicalManifoldWithBoundary_piece hc)).pathConnectedSpace
    let η := (PathConnectedSpace.somePath (⟨c, F'.mem_piece hc⟩ : F'.piece c) ⟨z, hz⟩).map
      continuous_subtype_val
    have h1 := mem_partialUnion_of_path h F hi η c.2
      (fun t => F'.piece_subset _ (Subtype.coe_prop _)) 1
    rwa [η.target] at h1
  · have := pathConnectedSpace_partialUnion h (F := F)
    exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn c.2
      hsub

variable (c : B.carrier)

/-- The vertex of the piece that contains `B`. -/
def partVertex : Piece (unionRight h c) (bandCut (unionBands h F hi)).surfaceᶜ :=
  Piece.of (cutSet_subset_compl _ (by
    rw [cutSet_bandCut]
    exact partialUnion_subset_cut h F hi (partialRight h _ c).2)) (qmk (.refl _))

variable [ConnectedSpace B.carrier] [ConnectedSpace X.carrier]

/-- The model of the vertex. -/
theorem exists_isVertexModel_partVertex :
    ∃ ε : Piece (partialRight h (boundaryPart A F) c)
        (inclusionMap (partialUnion h (boundaryPart A F)) ⁻¹' (unionBands h F hi).ends) →
        Piece (unionRight h c) (bandCut (unionBands h F hi)).surfaceᶜ,
      IsVertexModel ((bandCut (unionBands h F hi)).graph (unionRight h c)) (partVertex h F hi c)
        (partialHom h F c) ε := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hsub := partialUnion_subset_cut h F hi
  have hP : range (inclusionMap (partialUnion h (boundaryPart A F))) =
      piece (bandCut (unionBands h F hi)) (unionRight h c) := by
    rw [piece_bandCut]
    exact Subtype.range_coe.trans (piece_eq_partialUnion h F hi (partialRight h _ c)).symm
  have key := exists_isVertexModel (C := bandCut (unionBands h F hi))
    (f := inclusionMap (partialUnion h (boundaryPart A F))) (y := partialRight h _ c)
    (exists_nhds_loops_homotopic
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 3) X.carrier))
    IsEmbedding.subtypeVal (cutSet_bandCut (unionBands h F hi) ▸ hsub (partialRight h _ c).2) hP
    (injective_map_partialUnion h F hi) (.refl _)
  rw [ends_bandCut] at key
  have h1 : peripheral (inclusionMap (partialUnion h (boundaryPart A F)))
      (s := partialRight h _ c) (.refl (unionRight h c)) = partialHom h F c :=
    MonoidHom.ext fun l => congrArg
      (fun e : FundamentalGroup X.carrier (unionRight h c) ≃* FundamentalGroup X.carrier _ =>
        e.symm (partialHom h F c l)) (mulEquivOfPath_refl (unionRight h c))
  rw [← h1]
  exact key

/-- **The stabiliser of the vertex.** -/
theorem range_partialHom :
    (partialHom h F c).range = stabilizer (FundamentalGroup X.carrier (unionRight h c))
      (partVertex h F hi c) := by
  obtain ⟨ε, hε⟩ := exists_isVertexModel_partVertex h F hi c
  exact hε.range_eq

/-- **The edges at the vertex** are the subgroups that belong to the ends of the bands. -/
theorem edgeSubgroups_partVertex :
    edgeSubgroups ((bandCut (unionBands h F hi)).graph (unionRight h c)) (partialHom h F c)
        (partVertex h F hi c) =
      arcSubgroups ((partialLeft h (boundaryPart A F)).comp (interMap F.ends _))
        (partialRight h _ c) := by
  obtain ⟨ε, hε⟩ := exists_isVertexModel_partVertex h F hi c
  have hr : range ((partialLeft h (boundaryPart A F)).comp (interMap F.ends _)) =
      inclusionMap (partialUnion h (boundaryPart A F)) ⁻¹' (unionBands h F hi).ends := by
    rw [ends_unionBands]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.2.1, rfl⟩
    · rintro ⟨p, hp, hy⟩
      have hpO : p ∈ boundaryPart A F := by
        rcases y.2 with ⟨q, hq, hqy⟩ | ⟨q, hq⟩
        · obtain rfl := h.2.2.2.2.1 (hqy.trans hy.symm)
          exact hq
        · obtain ⟨s, hs, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 (hy.trans hq.symm)
          exact mem_iUnion.2 ⟨s, hs ▸ F.mem_piece (boundaryInclusion_mem_cut A F s)⟩
      exact ⟨⟨p, hp, hpO⟩, Subtype.ext hy⟩
  have he : IsEmbedding (partialLeft h (boundaryPart A F)) :=
    .of_comp (partialLeft h _).continuous continuous_subtype_val
      ((isClosedEmbedding_unionLeft h).isEmbedding.comp .subtypeVal)
  have he' : IsEmbedding (partialLeft h (boundaryPart A F) ∘ interMap F.ends _) :=
    he.comp (.inclusion inter_subset_right)
  rw [hε.edgeSubgroups_eq, range_stabilizer_piece, ← hr]
  exact (arcSubgroups_eq_range he' _).symm

end UniversalPairing
