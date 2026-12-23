/-
The outer pieces of a cut along tori, with collars at the tori of the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.TorusBands
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SurfaceVertices

/-!
# Outer bands

A three-manifold over a surface is cut along a least family of tori.  The bands about these tori and
a further band for each torus in the boundary cut out the pieces at the boundary: the outer pieces,
and collars of the tori.  The classes of the paths through these pieces are the elements of the
fundamental group that carry the vertex of one component of the boundary to that of another one.

## Main definitions

* `UniversalPairing.IsOuterBands`: these families of bands.

## Main results

* `UniversalPairing.IsLeastCut.exists_isOuterBands`: their existence.
* `UniversalPairing.IsOuterBands.mem_pieceArcs_iff`: the paths through the pieces.
-/

noncomputable section

open Set Function Topology BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2}

theorem mk_mem_nonTori_iff {s : S.carrier} : ConnectedComponents.mk s ∈ nonTori S ↔
    IsEmpty (connectedComponent s ≃ₜ Circle × Circle) := by
  have h : connectedComponent (Quotient.out (ConnectedComponents.mk s)) = connectedComponent s :=
    ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (ConnectedComponents.mk s))
  exact iff_of_eq (congrArg (fun T : Set S.carrier => IsEmpty (T ≃ₜ Circle × Circle)) h)

variable {A : SigmaManifold S} {C : TwoSidedCut A.carrier} {E : TopBandFamily A.carrier}

/-- **The bands of a cut with collars at the tori of the boundary.**  The pieces at the other
components of the boundary are those of the cut, up to a thin collar. -/
structure IsOuterBands (C : TwoSidedCut A.carrier) (E : TopBandFamily A.carrier) : Prop where
  cut_subset : E.cut ⊆ cutSet C.collar
  hasTorusCollars : HasTorusCollars A E
  isGeomAtoroidal (v : OuterPiece A E) : IsGeomAtoroidal v.1
  pieceArcs_subset {a : A.carrier} {s t : S.carrier} : ConnectedComponents.mk s ∈ nonTori S →
    ConnectedComponents.mk t ∈ nonTori S → ∀ (g : Path a (boundaryInclusion A s))
      (g' : Path a (boundaryInclusion A t)),
        pieceArcs (cutSet C.collar) g g' ⊆ pieceArcs E.cut g g'

/-- **A least cut has such a family of bands.** -/
theorem IsLeastCut.exists_isOuterBands [ConnectedSpace A.carrier] (hC : IsLeastCut C)
    (hA : Manifold3.IsIrreducible A.carrier)
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s)) :
    ∃ E : TopBandFamily A.carrier, IsOuterBands C E := by
  obtain ⟨𝒯, h, -, h'⟩ := id hC
  obtain ⟨F, hF, -⟩ := exists_topBandFamily_of_collar h h' hC.range_subset_interior
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_hasTorusCollars_isGeomAtoroidal hinj
    (hC.isGeomAtoroidal_outerPiece hA hinj hF)
  rw [hF] at h1 h4
  exact ⟨E, h1, h2, h3, h4⟩

/-- **The paths through the pieces at the boundary** carry the vertex of the one component of the
boundary to that of the other one. -/
theorem IsOuterBands.mem_pieceArcs_iff (h : IsOuterBands C E) {a : A.carrier} {s t : S.carrier}
    (hs : boundaryInclusion A s ∈ C.surfaceᶜ) (ht : boundaryInclusion A t ∈ C.surfaceᶜ)
    (g : Path a (boundaryInclusion A s)) (g' : Path a (boundaryInclusion A t))
    (x : FundamentalGroup A.carrier a) :
    x ∈ pieceArcs (boundaryPart A E) g g' ↔ x • boundaryVertex hs g = boundaryVertex ht g' := by
  have hmem (s : S.carrier) : boundaryInclusion A s ∈ cutSet C.collar :=
    h.cut_subset (boundaryInclusion_mem_cut A E s)
  have hbp {s t : S.carrier} (η : Path (boundaryInclusion A s) (boundaryInclusion A t))
      (hη : ∀ r, η r ∈ torusBoundary A.carrier) (r) : η r ∈ boundaryPart A E := by
    obtain ⟨u, hu⟩ := (range_boundaryMap A).superset (hη r).1
    exact hu ▸ (boundaryPartMap A E u).2
  -- the paths through the collars
  have key {s t : S.carrier} (hs' : ConnectedComponents.mk s ∉ nonTori S)
      (η : Path (boundaryInclusion A s) (boundaryInclusion A t))
      (hη : ∀ r, η r ∈ boundaryPart A E) :
      ∃ β : Path s t, (β.map (boundaryInclusion A).continuous).Homotopic η := by
    let η' : Path (boundaryPartMap A E s) (boundaryPartMap A E t) :=
      ⟨⟨fun r => ⟨η r, hη r⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩
    obtain ⟨β, hβ⟩ := h.hasTorusCollars s t hs' (pathArrow η')
    exact ⟨β, (Path.Homotopic.Quotient.eq.1 hβ).map (inclusionMap (boundaryPart A E))⟩
  have hmk {s t : S.carrier} (β : Path s t) : ConnectedComponents.mk s = ConnectedComponents.mk t :=
    ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range β.continuous).subset_connectedComponent
      ⟨1, β.target⟩ ⟨0, β.source⟩)
  by_cases hs' : ConnectedComponents.mk s ∈ nonTori S <;>
    by_cases ht' : ConnectedComponents.mk t ∈ nonTori S
  · rw [boundaryVertex_of_isEmpty g hs (mk_mem_nonTori_iff.1 hs'),
      boundaryVertex_of_isEmpty g' ht (mk_mem_nonTori_iff.1 ht'), Sum.smul_inl, Sum.inl.injEq]
    constructor
    · rintro ⟨η, hη, rfl⟩
      refine (smul_of_eq_of_iff hs ht g g' _).2 ⟨η, fun r => ?_, rfl⟩
      obtain ⟨u, hu⟩ := mem_iUnion.1 (hη r)
      exact cutSet_subset_compl C (h.cut_subset (E.piece_subset _ hu))
    · intro hx
      obtain ⟨η, hη, rfl⟩ := (mem_pieceArcs_piece_iff (hmem s) (hmem t) g g' x).2 hx
      obtain ⟨η', hη', hx'⟩ := h.pieceArcs_subset hs' ht' g g'
        ⟨η, fun r => connectedComponentIn_subset _ _ (hη r), rfl⟩
      exact ⟨η', fun r => mem_iUnion.2 ⟨s, (isPreconnected_range η'.continuous)
        |>.subset_connectedComponentIn ⟨0, η'.source⟩ (range_subset_iff.2 hη') ⟨r, rfl⟩⟩, hx'⟩
  · rw [boundaryVertex_of_isEmpty g hs (mk_mem_nonTori_iff.1 hs'), boundaryVertex_of_nonempty g' ht
      (not_isEmpty_iff.1 (mt mk_mem_nonTori_iff.2 ht'))]
    refine iff_of_false ?_ (by simp)
    rintro ⟨η, hη, -⟩
    obtain ⟨β, -⟩ := key ht' η.symm fun r => hη _
    exact ht' (hmk β ▸ hs')
  · rw [boundaryVertex_of_isEmpty g' ht (mk_mem_nonTori_iff.1 ht'), boundaryVertex_of_nonempty g hs
      (not_isEmpty_iff.1 (mt mk_mem_nonTori_iff.2 hs'))]
    refine iff_of_false ?_ (by simp)
    rintro ⟨η, hη, -⟩
    obtain ⟨β, -⟩ := key hs' η hη
    exact hs' (hmk β ▸ ht')
  · have hs'' := not_isEmpty_iff.1 (mt mk_mem_nonTori_iff.2 hs')
    rw [boundaryVertex_of_nonempty g hs hs'', boundaryVertex_of_nonempty g' ht
      (not_isEmpty_iff.1 (mt mk_mem_nonTori_iff.2 ht')), Sum.smul_inr, Sum.inr.injEq]
    refine Iff.trans ?_ (smul_of_eq_of_iff _ _ g g' x).symm
    constructor
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨β, hβ⟩ := key hs' η hη
      exact ⟨β.map (boundaryInclusion A).continuous, apply_mem_torusBoundary (range_boundaryMap A) β
        (boundaryInclusion_mem_torusBoundary_iff.2 hs''), congrArg FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.eq.2 (.hcomp (.refl _) (hβ.symm.hcomp (.refl _))))⟩
    · rintro ⟨η, hη, hx⟩
      exact ⟨η, hbp η hη, hx⟩

end UniversalPairing
