/-
Standard pants decompositions with seams as markings by straight triangles.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves

/-!
# Standard pants decompositions as markings by straight triangles

## Main definitions

* `FurtherNotions.SeamMoves.ofStandard`: the marking by straight triangles of a standard pants
  decomposition with seams.
* `FurtherNotions.SeamMoves.torusMarking`: the torus with one hole has a marking with the cut `u = -1`,
  whose seam between the two sides of the cut closes up to the circle `w = i`.
-/

open scoped Manifold ContDiff
open Surface Surface.Planar FurtherTheory BordismPresentation
open FurtherTheory.Marking (IsOfSeams ofSeams)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- A standard pants decomposition with seams as a marking by straight triangles. -/
def ofStandard (M : Surface.Marking X) (hM : M.IsStandard) :
    FurtherTheory.Marking X IsStraightTriangle :=
  ofSeams M fun x hx => by
    obtain ⟨φ, ⟨hφ, hs⟩, hxφ⟩ := hM x hx
    exact ⟨φ, standardSeams, isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩, hφ, hxφ, hs⟩

/-- It has the same curves, points and seams. -/
theorem isOfSeams_ofStandard (M : Surface.Marking X) (hM : M.IsStandard) :
    IsOfSeams M (ofStandard M hM) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The marking of the torus with one hole. -/
def torusMarking : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle :=
  ofStandard OneHoledTorus.marking OneHoledTorus.isStandard_marking

end FurtherNotions.SeamMoves
