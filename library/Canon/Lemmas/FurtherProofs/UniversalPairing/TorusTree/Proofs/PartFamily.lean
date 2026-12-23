/-
The bands that bound a part of the tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Part
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Bands
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.BoundaryVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SubCutEnds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Surface

/-!
# The bands that bound a part of the tree of tori

A three-manifold with boundary is cut along a least family of tori, and an invariant part of the
tree of this cut contains all leaves.  The tori whose edges do not belong to the part are the
middles of a family of bands.  The pieces of the cut along these bands that meet the boundary are
the parts of the tree at the vertices of the boundary components.

## Main definitions

* `UniversalPairing.IsPartFamily`: these bands.

## Main results

* `UniversalPairing.IsLeastCut.exists_isPartFamily`: their existence.
* `UniversalPairing.IsPartFamily.mem_pieceArcs_iff`: the paths through these pieces.
* `UniversalPairing.IsPartFamily.mem_arcSubgroups_iff`: the groups of their ends.
-/

noncomputable section

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- **Parts that contain all leaves.** A subgraph of a tree with additional leaves that contains the
edges of all leaves joins two vertices if and only if it joins their feet in the old tree. -/
theorem reachable_comap_inl_iff {V B : Type*} {T : SimpleGraph V} {r : B → V}
    {F : SimpleGraph (V ⊕ B)} (hF : F ≤ addLeaves T r) (hr : ∀ b, F.Adj (.inr b) (.inl (r b)))
    {x y : V ⊕ B} :
    (F.comap Sum.inl).Reachable (x.elim id r) (y.elim id r) ↔ F.Reachable x y := by
  have h (x : V ⊕ B) : F.Reachable x (.inl (x.elim id r)) := by
    rcases x with v | b
    exacts [.refl _, (hr b).reachable]
  refine ⟨fun hxy => ((h x).trans (hxy.map (⟨Sum.inl, fun h => h⟩ : F.comap Sum.inl →g F))).trans
    (h y).symm, fun hxy => reachable_of_collapse _ (fun x y hxy => ?_) hxy⟩
  have hT := hF hxy
  rcases x with v | b <;> rcases y with w | c
  · exact .inr hxy
  · exact .inl ((addLeaves_inl_inr (T := T)).1 hT).symm
  · exact .inl ((addLeaves_inr_inl (T := T)).1 hT)
  · exact hT.elim

section Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {C : TwoSidedCut M} {a : M}
  {F : SimpleGraph (Piece a C.surfaceᶜ)}

/-- The tori of a least cut that do not belong to an invariant part of its tree are the middles of
bands. -/
theorem IsLeastCut.exists_topBandFamily_cutPart (h : IsLeastCut C)
    (hF : ∀ (g : FundamentalGroup M a) {v w}, F.Adj v w → F.Adj (g • v) (g • w)) :
    ∃ R : TopBandFamily M, R.cut = cutSet (subCut C cutPart_subset (isClopen_cutPart hF)).collar ∧
      R.ends = collarEnds (subCut C cutPart_subset (isClopen_cutPart hF)) := by
  have hint := h.range_subset_interior
  obtain ⟨𝒯, h, -, hC⟩ := h
  refine exists_topBandFamily_of_subset (𝒰 := {T ∈ 𝒯 | (T ∩ cutPart C F).Nonempty}) h
    (sep_subset _ _) (Subset.antisymm (fun y hy => ?_) ?_)
    ((range_comp_subset_range (Prod.map (inclusion cutPart_subset) id) C.collar).trans hint)
  · obtain ⟨T, hT, hyT⟩ := hC.subset (cutPart_subset hy)
    exact ⟨T, ⟨hT, y, hyT, hy⟩, hyT⟩
  · rintro y ⟨T, ⟨hT, z, hzT, hz⟩, hyT⟩
    obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
    let η := PathConnectedSpace.somePath (e.symm ⟨z, hzT⟩) (e.symm ⟨y, hyT⟩)
    have hj : JoinedIn C.surface z y :=
      ⟨(η.map (continuous_subtype_val.comp e.continuous)).cast (by simp) (by simp), fun t =>
        hC.superset ⟨T, hT, (e (η t)).2⟩⟩
    have p := qmk (PathConnectedSpace.somePath a z)
    exact (mem_cutPart_iff hF hj (cutPart_subset hz) p).2
      ((mem_cutPart_iff hF (.refl (cutPart_subset hz)) (cutPart_subset hz) p).1 hz)

end Family

/-- The lifted piece at a vertex of a boundary component. -/
theorem elim_smul_boundaryVertex {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {a x : M}
    (hB : torusBoundary M ⊆ C.surfaceᶜ) (hx : x ∈ C.surfaceᶜ) (g : Path a x)
    (y : FundamentalGroup M a) : (y • boundaryVertex hx g).elim id (leafVertex a hB) =
      y • Piece.of hx (qmk g) := by
  by_cases h : x ∈ torusBoundary M
  · rw [boundaryVertex_of_mem hx h]
    exact leafVertex_smul hB y _
  · rw [boundaryVertex_of_notMem hx h]
    rfl

section Surface

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S}
  [PathConnectedSpace A.carrier] [LocallyPathConnectedSpace A.carrier] {C : TwoSidedCut A.carrier}
  {a : A.carrier} {hB : torusBoundary A.carrier ⊆ C.surfaceᶜ}
  {F : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier))}
  {R : TopBandFamily A.carrier}

/-- **The bands that bound a part of the tree of tori.**  The part is invariant and contains all
leaves, and the bands belong to the edges off the part. -/
structure IsPartFamily (hB : torusBoundary A.carrier ⊆ C.surfaceᶜ)
    (F : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)))
    (R : TopBandFamily A.carrier) : Prop where
  le : F ≤ torusTree C a hB
  smul_adj (g : FundamentalGroup A.carrier a) {v w} : F.Adj v w → F.Adj (g • v) (g • w)
  adj_leaf b : F.Adj (.inr b) (.inl (leafVertex a hB b))
  cut_eq : R.cut = cutSet (subCut C (cutPart_subset (F := F.comap Sum.inl))
    (isClopen_cutPart fun g _ _ h => smul_adj g h)).collar
  ends_eq : R.ends = collarEnds (subCut C (cutPart_subset (F := F.comap Sum.inl))
    (isClopen_cutPart fun g _ _ h => smul_adj g h))

/-- **Each invariant part of the tree of a least cut** that contains all leaves is bounded by
bands. -/
theorem IsLeastCut.exists_isPartFamily (h : IsLeastCut C) (hFT : F ≤ torusTree C a hB)
    (hF : ∀ (g : FundamentalGroup A.carrier a) {v w}, F.Adj v w → F.Adj (g • v) (g • w))
    (hleaf : ∀ b, F.Adj (.inr b) (.inl (leafVertex a hB b))) :
    ∃ R : TopBandFamily A.carrier, IsPartFamily hB F R := by
  obtain ⟨R, h1, h2⟩ := h.exists_topBandFamily_cutPart (F := F.comap Sum.inl) fun g _ _ h => hF g h
  exact ⟨R, hFT, hF, hleaf, h1, h2⟩

namespace IsPartFamily

variable (h : IsPartFamily hB F R) {s t : S.carrier} (hs : boundaryInclusion A s ∈ C.surfaceᶜ)
  (g : Path a (boundaryInclusion A s))
include h

/-- **The paths through a part** that meets the boundary. -/
theorem mem_pieceArcs_iff (ht : boundaryInclusion A t ∈ C.surfaceᶜ)
    (g' : Path a (boundaryInclusion A t)) (x : FundamentalGroup A.carrier a) :
    x ∈ pieceArcs (boundaryPart A R) g g' ↔
      F.Reachable (x • boundaryVertex hs g) (boundaryVertex ht g') := by
  have hcut s := h.cut_eq ▸ boundaryInclusion_mem_cut A R s
  have h1 : R.piece (boundaryInclusion A s) = piece _ (boundaryInclusion A s) :=
    congrArg (connectedComponentIn · _) h.cut_eq
  rw [pieceArcs_boundaryPart, h1, mem_pieceArcs_piece_iff (hcut s) (hcut t)]
  have h2 := elim_smul_boundaryVertex hB ht g' 1
  rw [one_smul, one_smul] at h2
  rw [← reachable_comap_inl_iff h.le h.adj_leaf]
  change _ ↔ (F.comap Sum.inl).Reachable ((x • boundaryVertex hs g).elim id (leafVertex a hB))
    ((boundaryVertex ht g').elim id (leafVertex a hB))
  have hFC : F.comap Sum.inl ≤ C.graph a := fun _ _ h' => h.le h'
  rw [elim_smul_boundaryVertex, h2, reachable_iff_ofSubset_eq exists_nhds_loops_null hFC
    (fun g _ _ => h.smul_adj g)]
  rfl

/-- **The frontier of a part** that meets the boundary: the groups of the ends of the bands are the
groups of the edges that lead out of the part. -/
theorem mem_arcSubgroups_iff
    (D : Subgroup (FundamentalGroup (boundaryPart A R) (boundaryPartMap A R s))) :
    D ∈ arcSubgroups (interMap R.ends (boundaryPart A R)) (boundaryPartMap A R s) ↔
      IsFrontierGroup (torusTree C a hB) F (boundaryVertex hs g)
        (D.map (peripheral (inclusionMap (boundaryPart A R)) (s := boundaryPartMap A R s) g)) := by
  have hFC : F.comap Sum.inl ≤ C.graph a := fun _ _ h' => h.le h'
  have hF' (g : FundamentalGroup A.carrier a) {v w} (h' : (F.comap Sum.inl).Adj v w) :
      (F.comap Sum.inl).Adj (g • v) (g • w) := h.smul_adj g h'
  have hO : boundaryPart A R ⊆ R.cut := iUnion_subset fun s => R.piece_subset _
  rw [h.ends_eq, mem_arcSubgroups_collarEnds_iff exists_nhds_loops_null hFC hF' (h.cut_eq ▸ hO)
    (fun η hx hη => ?_) (boundaryPartMap A R s).2 hs g (injective_map_boundaryPart _)]
  · have hreach (b : Piece a C.surfaceᶜ) : (F.comap Sum.inl).Reachable (Piece.of hs (qmk g)) b ↔
        F.Reachable (boundaryVertex hs g) (.inl b) := by
      have h1 := elim_smul_boundaryVertex hB hs g 1
      rw [one_smul, one_smul] at h1
      rw [← h1]
      exact reachable_comap_inl_iff h.le h.adj_leaf (y := .inl b)
    have hstab (b : Piece a C.surfaceᶜ) : stabilizer (FundamentalGroup A.carrier a)
        (Sum.inl b : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) = stabilizer _ b :=
      Subgroup.ext fun x => Sum.inl_injective.eq_iff
    constructor
    · rintro ⟨b, c, hb, hbc, hF', hD⟩
      exact ⟨.inl b, .inl c, (hreach b).1 hb, hbc, hF', by rw [hstab, hstab]; exact hD⟩
    · rintro ⟨b | b, c | c, hb, hbc, hF', hD⟩
      · rw [hstab, hstab] at hD
        exact ⟨b, c, (hreach b).2 hb, hbc, hF', hD⟩
      · obtain rfl : leafVertex a hB c = b := hbc
        exact (hF' (h.adj_leaf c).symm).elim
      · obtain rfl : leafVertex a hB b = c := hbc
        exact (hF' (h.adj_leaf b)).elim
      · exact hbc.elim
  · obtain ⟨s, hs⟩ := mem_iUnion.1 hx
    intro t
    refine mem_iUnion.2 ⟨s, ?_⟩
    rw [TopBandFamily.piece, connectedComponentIn_eq hs]
    exact (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
      (range_subset_iff.2 fun u => h.cut_eq ▸ hη u) ⟨t, rfl⟩

end IsPartFamily

end Surface

end UniversalPairing
