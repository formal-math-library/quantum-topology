/-
A diagram of a knot gives a Seifert picture.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutExists
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutPlane
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutLift
import Canon.Lemmas.Diagram.PlaneIsotopyLink

/-!
# The Seifert picture of a diagram

A knot of `ℝ³` with a given diagram is isotopic to a knot whose image is the knot of a valid
Seifert picture, with one Seifert circle for every circle of the smoothing of the diagram along
the orientation and one window for every crossing.

## Main statements

* `Knot.SeifertAlgorithm.exists_seifertPicture`.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm

open Diagram

/-- **The picture of a layout is valid.** -/
theorem IsLayout.isValid {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    {par step : P.Dart → ℝ} {l : ℝ} (h : IsLayout o D par step l) (M : BandModel) :
    (layoutPicture o D par step l M).IsValid M where
  isClosedChain := h.isClosedChain M
  isPlaneCurveAt j _ hp := h.isPlaneCurveAt M j hp
  disjoint := h.disjoint_circle M
  win_disjoint := h.win_disjoint
  inter_win := h.inter_win M
  left_mem := layoutPicture_left_mem o D par step l M
  right_mem := layoutPicture_right_mem o D par step l M
  exists_free := h.exists_free M

/-- **Seifert's algorithm, in the plane.**  Let `(P, o)` be a diagram of the knot `L` of `ℝ³`.  For
every band model there are a valid picture, with Seifert circles indexed by those of `(P, o)` and
windows indexed by the crossings of `P`, and a knot isotopic to `L` whose image is the knot of the
picture. -/
theorem exists_seifertPicture (M : BandModel) {P : Diagram.PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) E3 1} (hD : P.IsDiagramOf o L) :
    ∃ (S : SeifertPicture (P.Circle (P.seifertResolution o)) P.Crossing)
      (L' : Knot.Link (𝓡 3) E3 1), S.IsValid M ∧ L'.carrier = S.edge M ∧ L.IsotopicB L' := by
  obtain ⟨D₀, hP, hDL⟩ := hD
  obtain ⟨D, par, step, l, hiso, hlay⟩ := exists_isLayout hP
  obtain ⟨L', hproj, hcar⟩ := hlay.exists_link M
  refine ⟨layoutPicture o D par step l M, L', hlay.isValid M, ?_, ?_⟩
  · rw [hcar, ← hlay.iUnion_circle_diff M]
    rfl
  · exact (hiso.isDiagramOf hDL).isotopic hproj.isDiagramOf

end Knot.SeifertAlgorithm
