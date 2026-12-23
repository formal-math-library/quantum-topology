/-
Every knot of the 3-sphere has data for its instanton homology.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve
import Canon.Lemmas.FurtherNotions.ClosureFrame.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data

/-!
# Data for the instanton homology of knots

Every knot of the 3-sphere has a preferred closure with a standard curve whose manifold has an
oriented frame; so this closure has charts, a metric, a perturbation and orientations from which
the instanton homology of the knot is computed.

## Main results

* `FurtherNotions.ClosureFrame.exists_knotData_of_connectedSpace`: data on a framed closure.
* `FurtherNotions.ClosureFrame.exists_knotData_of_isOddCurve`: the same for knots of the 3-sphere.
* `FurtherNotions.ClosureFrame.exists_knotData`: data of every knot.
-/

open Set
open scoped Manifold ContDiff
open InstantonFloer.Admissible FurtherProofs.InstantonKnot
open Metric (sphere)

noncomputable section

namespace FurtherNotions.ClosureFrame

/-- A connected closure whose manifold has an oriented frame has data for every odd curve off the
exterior. -/
theorem exists_knotData_of_connectedSpace {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1}
    {oZ : Manifold.Orientation (𝓡 3) Z} (G : Sutured.KnotClosure K oZ) [ConnectedSpace G.Y]
    (hG : Nonempty (InstantonFloer.Closed.OrientedFrame G.orientation)) {w : Set G.Y}
    (hw : IsOddCurve G.closure w) (hM : Disjoint w (range G.closure.inclM)) :
    ∃ D : KnotData K oZ, ∃ h : D.geometry = G, h ▸ D.curve = w := by
  have h := hw.meetsOddly
  let A : Marked := {
    Y := G.Y
    orientation := G.orientation
    surface := G.closure.dual
    contMDiff_surface := G.closure.contMDiff_dual
    norm_surface := G.closure.norm_dual
    regular_surface := G.closure.dual_regular
    grading := G.closure.dual
    contMDiff_grading := G.closure.contMDiff_dual
    norm_grading := G.closure.norm_dual
    curve := w
    isTransverseCurve := h.1
    odd_ncard := h.2
    genus := G.closure.genus }
  obtain ⟨a, ⟨d⟩⟩ := A.exists_orientationData hG
  exact ⟨⟨G, w, hw, hM, a, d, _, rfl⟩, rfl, rfl⟩

/-- A closure for a knot of the 3-sphere whose manifold has an oriented frame has data for every odd
curve off the exterior. -/
theorem exists_knotData_of_isOddCurve
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (G : Sutured.KnotClosure K)
    (hG : Nonempty (InstantonFloer.Closed.OrientedFrame G.orientation)) {w : Set G.Y}
    (hw : IsOddCurve G.closure w) (hM : Disjoint w (range G.closure.inclM)) :
    ∃ D : KnotData K, ∃ h : D.geometry = G, h ▸ D.curve = w :=
  have := connectedSpace_knotClosure G
  exists_knotData_of_connectedSpace G hG hw hM

/-- **Every knot has data for its instanton homology**, on a preferred closure with a standard
curve. -/
theorem exists_knotData (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ D : KnotData K, GaugeAnalysis.IsPreferredClosure D.geometry ∧
      IsStandardCurve D.geometry.closure D.curve := by
  obtain ⟨G, w, hG, hw, he⟩ := exists_closure_orientedFrame K
  obtain ⟨D, rfl, rfl⟩ := exists_knotData_of_isOddCurve G he hw.isOddCurve hw.disjoint_inclM
  exact ⟨D, hG, hw⟩

end FurtherNotions.ClosureFrame

end
