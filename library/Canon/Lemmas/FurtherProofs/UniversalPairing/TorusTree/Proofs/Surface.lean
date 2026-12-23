/-
The components of the boundary in the tree of a torus decomposition.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.PieceArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Vertices
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# The boundary in the tree of tori

An arc from the base point to the boundary of a manifold reaches a lifted boundary component.  It is
a leaf of the tree of tori if the component is a torus, and otherwise it lies in a lifted piece.
The stabiliser of the leaf is the group of the component, and the stabiliser of the piece consists
of the loops through this piece.

## Main results

* `UniversalPairing.mem_pieceArcs_piece_iff`: loops through a piece and lifted pieces.
* `UniversalPairing.smul_leaf_iff`: the stabiliser of a leaf.
-/

noncomputable section

open CategoryTheory Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- A loop along two arrows and back along a third one. -/
theorem eq_comp_inv_iff {C : Type*} [Groupoid C] {a x y : C} (g : a ⟶ x) (e : x ⟶ y) (g' : a ⟶ y)
    (l : a ⟶ a) : l = g ≫ e ≫ Groupoid.inv g' ↔ g' = (Groupoid.inv l ≫ g) ≫ e := by
  constructor
  · rintro rfl
    simp
  · intro h
    rw [h]
    simp

variable {M : Type*} [TopologicalSpace M] {a x y : M}

/-- Loops that run along an arc, a path of `W` and another arc carry the lifted component of `W` at
the first arc to that at the second. -/
theorem smul_of_eq_of_iff {W : Set M} (hx : x ∈ W) (hy : y ∈ W) (g : Path a x) (g' : Path a y)
    (l : FundamentalGroup M a) : l • Piece.of hx (qmk g) = Piece.of hy (qmk g') ↔
      ∃ η : Path x y, (∀ t, η t ∈ W) ∧
        l = FundamentalGroup.fromPath (qmk (g.trans (η.trans g'.symm))) := by
  rw [Piece.smul_of, Piece.of_eq_of_iff]
  exact exists_congr fun η => and_congr_right fun _ => (eq_comp_inv_iff (C := FundamentalGroupoid M)
    (a := .mk a) (x := .mk x) (y := .mk y) (qmk g) (qmk η) (qmk g') l.toPath).symm

/-- **The loops through a piece** along two arcs carry the lifted piece at the first to that at the
second. -/
theorem mem_pieceArcs_piece_iff [T2Space M] {C : TwoSidedCut M} (hx : x ∈ cutSet C.collar)
    (hy : y ∈ cutSet C.collar) (g : Path a x) (g' : Path a y) (l : FundamentalGroup M a) :
    l ∈ pieceArcs (piece C x) g g' ↔ l • Piece.of (cutSet_subset_compl C hx) (qmk g) =
      Piece.of (cutSet_subset_compl C hy) (qmk g') := by
  rw [smul_of_eq_of_iff]
  constructor
  · rintro ⟨η, hη, hl⟩
    exact ⟨η, fun t => cutSet_subset_compl C (connectedComponentIn_subset _ _ (hη t)), hl⟩
  · rintro ⟨η, hη, hl⟩
    obtain ⟨η', hη', h⟩ := exists_pushed C η hη hx hy
    refine ⟨η', mem_piece_of_path (mem_connectedComponentIn hx) η' hη', hl.trans ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 h]

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {a : A.carrier}

/-- **The stabiliser of a leaf** is the group of its boundary torus. -/
theorem smul_leaf_iff {s : S.carrier} (hs : boundaryInclusion A s ∈ torusBoundary A.carrier)
    (g : Path a (boundaryInclusion A s)) (l : FundamentalGroup A.carrier a) :
    l • Piece.of hs (qmk g) = Piece.of hs (qmk g) ↔
      l ∈ (peripheral (boundaryInclusion A) g).range := by
  have hb : range (boundaryInclusion A) = Canon.manifoldBoundary 3 A.carrier :=
    A.isBoundary_boundaryMap.2.2.1.trans Canon.manifoldBoundary_eq_boundary.symm
  have he : IsEmbedding (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1
  rw [smul_of_eq_of_iff]
  constructor
  · rintro ⟨η, hη, rfl⟩
    choose β hβ using fun t => hb.superset (hη t).1
    let β' : Path s s := ⟨⟨β, he.continuous_iff.2 (η.continuous.congr fun t => (hβ t).symm)⟩,
      he.injective ((hβ 0).trans η.source), he.injective ((hβ 1).trans η.target)⟩
    have hη' : β'.map (boundaryInclusion A).continuous = η := Path.ext (funext hβ)
    exact ⟨FundamentalGroup.fromPath (qmk β'), hη' ▸ rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    refine ⟨β.map (boundaryInclusion A).continuous, fun t => ?_, rfl⟩
    exact subset_torusBoundary
      (isPreconnected_range (β.map (boundaryInclusion A).continuous).continuous)
      (range_subset_iff.2 fun t => hb.subset ⟨β t, rfl⟩)
      ⟨boundaryInclusion A s, ⟨0, by simp⟩, hs⟩ ⟨t, rfl⟩

end UniversalPairing
