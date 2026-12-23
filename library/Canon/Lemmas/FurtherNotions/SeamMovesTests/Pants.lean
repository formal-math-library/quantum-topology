/-
Markings of the pair of pants by straight triangles.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherTheory.PantsTriangle.Segments
import Canon.Surface.GraphMarking
import Canon.Surface.GraphMarking.Triangle

/-!
# Markings of the pair of pants

The standard pair of pants has a marking whose seams are the straight ones, and the half twist
carries it to another one.

## Main definitions

* `FurtherNotions.SeamMoves.straight`, `FurtherNotions.SeamMoves.turned`: the two markings.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar Surface.PantsModel FurtherTheory
open BordismPresentation.Markings (chart_seam)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {φ : ℂ → Pants}

/-- The straight seams of a chart of the pair of pants meet its interior. -/
theorem seamsIn_standardSeams
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) {U : Set Pants}
    (hU : IsCutComponent (𝓡∂ 2) ∅ U) :
    seamsIn ((fun s => φ '' s) '' standardSeams) U = (fun s => φ '' s) '' standardSeams :=
  subset_antisymm (fun _ h => h.1) (image_subset_iff.2 fun _ hs => ⟨mem_image_of_mem _ hs,
    (chart_seam hφ ((eq_of_isCutComponent hφ.2.2.1).trans (eq_of_isCutComponent hU).symm)
      isPantsSeams_standardSeams hs).2.2⟩)

/-- The marking of the pair of pants by the straight seams of a chart. -/
def ofChart (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    FurtherTheory.Marking eSurface IsStraightTriangle where
  curves := ∅
  points := ∅
  edges := (fun s => φ '' s) '' standardSeams
  distinguished := ∅
  finite_curves := finite_empty
  isSimpleClosedCurve := by simp
  pairwise_disjoint := pairwise_empty _
  disjoint_boundary := by simp
  points_subset := empty_subset _
  existsUnique_point := by simp
  distinguished_subset := empty_subset _
  edge_meets := forall_mem_image.2 fun s hs =>
    (chart_seam hφ rfl isPantsSeams_standardSeams hs).2.2.mono (inter_subset_inter_right _ (by
      obtain ⟨x, -, hx⟩ := hφ.2.2.1
      exact hx ▸ connectedComponentIn_subset _ _))
  exists_chart x hx := by
    refine .inl ⟨2, pantsHoles, standardSeams, ∅, φ, isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩,
      hφ, ?_, seamsIn_standardSeams hφ hφ.2.2.1, by simp [seamsIn]⟩
    rw [eq_of_isCutComponent hφ.2.2.1, ← eq_of_isCutComponent ⟨x, hx, rfl⟩]
    exact mem_connectedComponentIn hx

/-- The marking of the standard pair of pants by the straight seams. -/
def straight : FurtherTheory.Marking eSurface IsStraightTriangle :=
  ofChart isPieceChart_lift

/-- The marking of the standard pair of pants by the images of the straight seams under the half
twist. -/
def turned : FurtherTheory.Marking eSurface IsStraightTriangle :=
  ofChart isPieceChart_lift_halfTwist

end FurtherNotions.SeamMoves
