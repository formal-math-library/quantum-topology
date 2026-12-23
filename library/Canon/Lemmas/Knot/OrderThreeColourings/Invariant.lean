/-
The numbers of colourings that tell the Conway knot from the Kinoshita–Terasaka knot.
-/
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.OrderThreeColourings

/-!
# The colourings of every diagram of the Conway and Kinoshita–Terasaka knots

The number of colourings by the 56 elements of order three of `PSL(2, 7)` does not depend on the
diagram or on its direction, so the bounds for the two standard diagrams hold for every diagram
of the two knots.

## Main results

* `Knot.IsConwayKnot.eight_mul_le_numQuandleColourings`: at least `8 · 56` colourings.
* `Knot.IsKinoshitaTerasakaKnot.numQuandleColourings_le_seven_mul`: at most `7 · 56` colourings.
-/

open scoped Manifold
open Metric Diagram

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD} {o : P.Orientation}

/-- Two diagrams of a knot have equally many colourings. -/
theorem OrderThree.numQuandleColourings_eq_of_isDiagramOfSphere {D : PD} {o' : D.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hD : D.IsDiagramOfSphere o' K) :
    P.numQuandleColourings inversion = D.numQuandleColourings inversion := by
  have : Nonempty Colour := ⟨base⟩
  obtain ⟨L, hL, hPL⟩ := hP
  exact (hPL.orientedReidemeisterEquivalent
    (hD.isDiagramOf hL)).reidemeisterEquivalent.numQuandleColourings_eq inversion

/-- Every diagram of a Conway knot has at least `8 · 56` colourings by the elements of order three
of `PSL(2, 7)`. -/
theorem IsConwayKnot.eight_mul_le_numQuandleColourings (h : IsConwayKnot K)
    (hP : P.IsDiagramOfSphere o K) :
    8 * 56 ≤ P.numQuandleColourings OrderThree.inversion := by
  obtain ⟨o', ho'⟩ := h
  rw [OrderThree.numQuandleColourings_eq_of_isDiagramOfSphere hP ho']
  exact OrderThree.le_numQuandleColourings_conway

/-- Every diagram of a Kinoshita–Terasaka knot has at most `7 · 56` colourings by the elements of
order three of `PSL(2, 7)`. -/
theorem IsKinoshitaTerasakaKnot.numQuandleColourings_le_seven_mul (h : IsKinoshitaTerasakaKnot K)
    (hP : P.IsDiagramOfSphere o K) :
    P.numQuandleColourings OrderThree.inversion ≤ 7 * 56 := by
  obtain ⟨o', ho'⟩ := h
  rw [OrderThree.numQuandleColourings_eq_of_isDiagramOfSphere hP ho']
  exact OrderThree.numQuandleColourings_kinoshitaTerasaka_le

end Knot
