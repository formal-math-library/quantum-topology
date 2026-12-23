/-
Cuts drawn as round circles in the charts of the pieces of a marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RoundCut

/-!
# Markings with one more cut

A piece of a marking has charts from discs with a row of holes in which the edges lie in the lower
half.  Another marking may have a round circle about a real point of such a disc as one more cut.
The distinguished edges play no role here.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsRowDisc`: discs with a row of holes.
* `FurtherTheorems.MaximalMarkings.IsRowMap`: homeomorphisms between them which keep the lower halves.
* `FurtherTheorems.MaximalMarkings.IsLowerChart`: charts which draw the edges of a marking below.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut`: markings with one more cut.
* `FurtherTheorems.MaximalMarkings.IsSame`: markings up to isotopy and their distinguished edges.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The disc of radius `R` with holes of radius `1/2` about the points of `a` is a disc with a row
of disjoint holes. -/
structure IsRowDisc (R : ℝ) (a : Finset ℂ) : Prop where
  half_lt : 1 / 2 < R
  mem : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R
  pairwise : (a : Set ℂ).Pairwise fun z w => 1 < dist z w

/-- The closed lower half of a disc with holes. -/
def lowerHalf (R : ℝ) (a : Finset ℂ) : Set ℂ :=
  holedDisc R a ∩ {z | z.im ≤ 0}

/-- The holes to the left of a circle about a real point. -/
def leftHoles (a : Finset ℂ) (b r : ℝ) : Finset ℝ :=
  (a.image Complex.re).filter fun y => y < b ∧ r < |y - b|

/-- The map `ρ` is a homeomorphism of one disc with holes onto another which preserves orientation,
boundary circles, their lowest points and the lower half. -/
structure IsRowMap (R' : ℝ) (a' : Finset ℂ) (R : ℝ) (a : Finset ℂ) (ρ : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn ρ (holedDisc R' a')
  bijOn : BijOn ρ (holedDisc R' a') (holedDisc R a)
  bijOn_open : BijOn ρ (openHoledDisc R' a') (openHoledDisc R a)
  isOrientationPreservingAt : ∀ z ∈ openHoledDisc R' a', IsOrientationPreservingAt ρ z
  image_mem_circles : ∀ K ∈ circles R' a', ρ '' K ∈ circles R a
  mapsTo_vertices : MapsTo ρ (vertices R' a') (vertices R a)
  im_nonpos_iff : ∀ z ∈ holedDisc R' a', (ρ z).im ≤ 0 ↔ z.im ≤ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- The map `φ` is a chart of a piece of the marking `M` from a disc with a row of holes.  The edges
of `M` in this piece are images of connected sets in the lower half. -/
structure IsLowerChart (M : Marking X) (R : ℝ) (a : Finset ℂ) (φ : ℂ → S) : Prop where
  isRowDisc : IsRowDisc R a
  isPieceChart : IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ
  edges : ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a),
    ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A

/-- The edge `A` is drawn from the outer circle. -/
def IsRoot (R : ℝ) (a : Finset ℂ) (φ : ℂ → S) (A : Set S) : Prop :=
  ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ -R * Complex.I ∈ s ∧ φ '' s = A

/-- The marking `N` has one cut more than `M`: the round circle of radius `r` about the real point
`b` in a chart `φ` of a piece of `M`, with the lowest point marked.  The edges of both markings in
this piece are drawn in the lower half, the other edges are the same. -/
structure IsDrawnCut (R : ℝ) (a : Finset ℂ) (φ : ℂ → S) (b r : ℝ) (N M : Marking X) : Prop where
  isLowerChart : IsLowerChart M R a φ
  isRoundCut : IsRoundCut R a b r
  curves : N.curves = insert (φ '' sphere (b : ℂ) r) M.curves
  points : N.points = insert (φ (b - r * Complex.I)) M.points
  edges_sdiff : N.edges \ seamsIn N.edges (φ '' openHoledDisc R a) =
    M.edges \ seamsIn M.edges (φ '' openHoledDisc R a)
  edges : ∀ A ∈ seamsIn N.edges (φ '' openHoledDisc R a),
    ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A

/-- The markings agree up to isotopy and the choice of their distinguished edges. -/
def IsSame (M N : Marking X) : Prop :=
  ∃ M' : Marking X, M ≈ M' ∧ M'.curves = N.curves ∧ M'.points = N.points ∧ M'.edges = N.edges

end FurtherTheorems.MaximalMarkings
