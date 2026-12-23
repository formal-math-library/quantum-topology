/-
Knots near the polygons of diagrams of the two knots of the exotic pair.
-/
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Canon.Lemmas.Diagram.PolygonRelabel
import Canon.Lemmas.Diagram.TurnedEnds
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.PolygonChain.RunDiagram

/-!
# Recognition of the two knots

A knot rounding an integer polygon which checked steps move to a polygon drawing the code of
`J(2, -3)`, or of `P(3, -3, -8)`, is up to its direction isotopic to every knot of that name.  The
code of the pretzel diagram is taken with its ends turned, so that the odd ends are above.

## Main definitions and results

* `Kirby.ExoticTrace.StandardDrawing.pretzelTurn`
* `Kirby.ExoticTrace.StandardDrawing.isotopicB_or_reverse_of_run_doubleTwist`
* `Kirby.ExoticTrace.StandardDrawing.isotopicB_or_reverse_of_run_pretzel`
-/

open scoped Manifold
open Diagram Kirby.DualHandles Knot.PolygonChain PolyLink Knot Metric

namespace Kirby.ExoticTrace.StandardDrawing

/-- The turns of the ends at the crossings of the pretzel diagram. -/
def pretzelTurn (c : (pretzel [3, -3, -8]).Crossing) : ZMod 4 :=
  if (pretzel [3, -3, -8]).oddOver c then 0 else 1

variable {m c : ℕ} {u : Fin (m + 1) → ℤ × ℤ × ℤ} {steps : List Step} {l e : List IntPoint}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Recognition of `J(2, -3)`.** -/
theorem isotopicB_or_reverse_of_run_doubleTwist
    {A B : Fin (Knot.doubleTwistDiagram 2 (-3)).numCrossings → Fin (m + 1)}
    {ε : Fin (Knot.doubleTwistDiagram 2 (-3)).numCrossings → ℤˣ}
    (hd : IntPolygon.Draws (Knot.doubleTwistDiagram 2 (-3)) u A B ε) (hc : 0 < c)
    (h₀ : (realLink (stateLists 1 [l])).Embedded)
    (hrun : run steps (scaleState c [l]) = some [e]) (hu : e.IsRotated (List.ofFn u))
    (hL : IsRoundedBy (realLink (stateLists 1 [l])) L) (hK : Knot.IsDoubleTwist 2 (-3) K) :
    L.toSphere.IsotopicB K ∨ L.toSphere.IsotopicB K.reverse := by
  obtain ⟨o', hK⟩ := hK
  obtain ⟨o, hd⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun s hs => hd.isDiagramOfPolygons hs) hc h₀ hrun hu hL
  exact hd.isotopicB_or_reverse hK

/-- **Recognition of `P(3, -3, -8)`.** -/
theorem isotopicB_or_reverse_of_run_pretzel
    {A B : Fin ((pretzel [3, -3, -8]).turnBy pretzelTurn).numCrossings → Fin (m + 1)}
    {ε : Fin ((pretzel [3, -3, -8]).turnBy pretzelTurn).numCrossings → ℤˣ}
    (hd : IntPolygon.Draws ((pretzel [3, -3, -8]).turnBy pretzelTurn) u A B ε) (hc : 0 < c)
    (h₀ : (realLink (stateLists 1 [l])).Embedded)
    (hrun : run steps (scaleState c [l]) = some [e]) (hu : e.IsRotated (List.ofFn u))
    (hL : IsRoundedBy (realLink (stateLists 1 [l])) L) (hK : Knot.IsPretzel [3, -3, -8] K) :
    L.toSphere.IsotopicB K ∨ L.toSphere.IsotopicB K.reverse := by
  obtain ⟨o', hK⟩ := hK
  have hiso : ((pretzel [3, -3, -8]).turnBy pretzelTurn).Iso (pretzel [3, -3, -8]) :=
    PD.Iso.symm ((PD.iso_iff _ _).2 ⟨_, _, (pretzel [3, -3, -8]).isIsoVia_turnBy pretzelTurn⟩)
  obtain ⟨o, hd⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun s hs => (hd.isDiagramOfPolygons hs).of_iso hiso) hc h₀ hrun hu hL
  exact hd.isotopicB_or_reverse hK

end Kirby.ExoticTrace.StandardDrawing
