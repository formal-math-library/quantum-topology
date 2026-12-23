/-
The tree of tori of a part of a closed union, in a tree of tori of the union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.RealSideMap
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.FarRegion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side

/-!
# The tree of tori of a part of a closed union

A closed three-manifold is the union of two manifolds with the same boundary.  It is cut along the
tori of the first part, the tori of the boundary and further surfaces.  Then every edge of the tree
of the first part is an edge of the tree of the union.

## Main results

* `UniversalPairing.IsTorusSide.exists_isSideMap`: the map of the edges, and the regions of the
  second part.
-/

noncomputable section

open BordismB Function LowDimensionalTopology.Chambers Set FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} [ConnectedSpace A.carrier]
  {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  [ConnectedSpace X.carrier] {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}
  {a : A.carrier} {C : TwoSidedCut A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))}

/-- **The edges of the first part of a closed union.**  The lifts of the second part belong to
regions, too.  A component of the boundary has the region of the second part behind it. -/
theorem IsTorusSide.exists_isSideMap (hA : IsTorusSide C g) (h : A.IsUnionAlong B α β X i j)
    (hinj : Injective (FundamentalGroup.map (unionLeft h) a)) {D : TwoSidedCut X.carrier}
    (hN : i '' (C.surface ∪ torusBoundary A.carrier) ⊆ D.surface)
    (hN' : IsClopen (Subtype.val ⁻¹' (i '' (C.surface ∪ torusBoundary A.carrier)) :
      Set D.surface)) :
    ∃ u r, ∃ ρ : Piece (unionLeft h a) (range j) →
        Piece (unionLeft h a) (i '' (C.surface ∪ torusBoundary A.carrier))ᶜ,
      IsSideMap (FundamentalGroup.map (unionLeft h) a) hA.tree (D.graph (unionLeft h a)) u r
        (Piece.ofSubset (compl_subset_compl.2 hN)) ∧
      (∀ (x : FundamentalGroup X.carrier (unionLeft h a)) v, ρ (x • v) = x • ρ v) ∧
      ∀ {s : S.carrier} (hs : boundaryInclusion A s ∈ C.surfaceᶜ)
        (hj : unionLeft h (boundaryInclusion A s) ∈ range j) (d : Path a (boundaryInclusion A s)),
          r (boundaryVertex hs d) = ρ (Piece.of hj ((qmk d).map (unionLeft h))) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hC : MapsTo (unionLeft h) C.surface (subCut D hN hN').surface :=
    fun x hx => ⟨x, .inl hx, rfl⟩
  have hT : MapsTo (unionLeft h) (torusBoundary A.carrier) (subCut D hN hN').surface :=
    fun x hx => ⟨x, .inr hx, rfl⟩
  obtain ⟨r, hr, hrC, hrB, hrx⟩ := exists_regions h (a := a) hA.range_subset_interior
    (E := subCut D hN hN') rfl hC hT
  obtain ⟨ρ, hρ, hρx⟩ := exists_farRegion h (N := i '' (C.surface ∪ torusBoundary A.carrier))
    (image_subset_range _ _) (unionLeft h a)
  have key {W : Set A.carrier} (hW : MapsTo (unionLeft h) W (subCut D hN hN').surface)
      (hW' : MapsTo (unionLeft h) W D.surface) (e : Piece a W) {c : ℝ} (hc : c ≠ 0) :
      Piece.ofSubset (compl_subset_compl.2 hN) (D.side hc (Piece.map (unionLeft h) hW' e)) =
        (subCut D hN hN').side hc (Piece.map (unionLeft h) hW e) := by
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    rfl
  obtain ⟨u, hu⟩ := UniversalPairing.exists_isSideMap exists_nhds_loops_null
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier))
    (isClosedEmbedding_unionLeft h).isEmbedding hinj
    (torusBoundary_subset_compl hA.range_subset_interior) isClosed_torusBoundary
    (fun x hx => hN (hC hx)) (fun x hx => hN (hT hx)) hN hN' hr
    (fun e => (congrArg₂ (s(·, ·)) (key hC _ e _) (key hC _ e _)).trans (hrC e).symm)
    fun b => (congrArg₂ (s(·, ·)) (key hT _ b _) (key hT _ b _)).trans (hrB b).symm
  exact ⟨u, r, ρ, hu, hρ, region_boundaryVertex h (E := subCut D hN hN') rfl _ hT hrB hrx hρx⟩

end UniversalPairing
