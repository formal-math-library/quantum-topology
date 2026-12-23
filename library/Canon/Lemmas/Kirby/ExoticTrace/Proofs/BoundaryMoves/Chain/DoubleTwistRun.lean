/-
The twisted position of the blow-down to J(2, -3), and a drawing of its diagram.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Drawings.Recognition
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.BlownDownKnot
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairMJoin
import Canon.Lemmas.FurtherNotions.WidePolygons

/-!
# The blow-down to `J(2, -3)`

Checked moves carry the component left by blowing down the circle of `pairMAtK` to a drawing of the
diagram of `J(2, -3)`.

## Main definitions and results

* `Kirby.ExoticTrace.Chain.isotopicB_or_reverse_pairMAtK`: the component is that knot up to
  direction.
* `Kirby.ExoticTrace.Chain.fennRourkeEquivalent_pairMAtK`: the blow-down to the framing `-1`.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink Metric
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

/-- The checked moves from `pairMAtKTurned` to a drawing of `J(2, -3)`. -/
def doubleTwistSteps : List Step :=
  [.delete 0 1, .delete 0 69, .delete 0 2, .delete 0 8, .delete 0 0, .delete 0 65, .delete 0 7,
   .delete 0 63, .delete 0 62, .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 3, .delete 0 46,
   .delete 0 56, .delete 0 10, .delete 0 0, .delete 0 0, .delete 0 43, .delete 0 8, .delete 0 43,
   .delete 0 8, .delete 0 0, .delete 0 8, .delete 0 0, .delete 0 0, .delete 0 36, .delete 0 8,
   .delete 0 0, .delete 0 0, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 0, .delete 0 2,
   .delete 0 0, .delete 0 0, .delete 0 20, .delete 0 32, .delete 0 6, .delete 0 7, .delete 0 2,
   .delete 0 1, .delete 0 0, .insert 0 1 (2750814, 466535, 3008442), .delete 0 1,
   .insert 0 0 (762104, 141613, 1761031), .delete 0 1, .delete 0 18,
   .insert 0 9 (993907, -968, 1330229), .delete 0 1, .insert 0 0 (1246143, 35768, 1414263),
   .delete 0 1, .insert 0 1 (308428, -357256, -647924), .delete 0 1, .delete 0 4,
   .insert 0 19 (1957029, 187269, -212484), .delete 0 1, .insert 0 1 (-101232, -138081, -799841),
   .delete 0 1, .delete 0 0, .insert 0 2 (65216, -779172, -326427), .delete 0 1,
   .insert 0 0 (-1124109, -201395, -506218), .delete 0 1, .delete 0 0, .delete 0 0,
   .insert 0 1 (651812, 302897, 1133897), .delete 0 1, .insert 0 10 (688583, -46142, 1509564),
   .delete 0 1, .insert 0 12 (391937, 255, 1770019), .delete 0 1,
   .insert 0 0 (268277, 67489, 563185), .delete 0 1, .insert 0 0 (-162969, 68220, 320131),
   .delete 0 1, .insert 0 16 (-144764, 314238, 454711), .delete 0 1,
   .insert 0 5 (-633524, -339524, -553841), .delete 0 1, .insert 0 0 (-145720, -559408, -472765),
   .delete 0 1, .insert 0 10 (-325453, -193408, -214737), .delete 0 1,
   .insert 0 11 (398366, -99749, -436035), .delete 0 1, .insert 0 10 (1267444, -1483407, -1269330),
   .delete 0 1, .insert 0 11 (2841716, 86128, -918540), .delete 0 1,
   .insert 0 2 (751639, 114888, 1725238), .insert 0 1 (744663, 97072, 1701375),
   .insert 0 1 (711197, 11608, 1586911), .insert 0 1 (702151, -11492, 1555972),
   .insert 0 5 (1314116, -25082, -382295), .insert 0 1 (1274768, -38078, -392688),
   .insert 0 2 (209762, -304468, -684513), .insert 0 1 (143984, -269276, -708906),
   .insert 0 3 (-46378, -419416, -399501), .insert 0 1 (21388, -474296, -444367),
   .insert 0 6 (743947, 114574, 1548041), .insert 0 1 (752355, 97386, 1585837),
   .insert 0 2 (719078, 50, 1794055), .insert 0 1 (694270, 66, 1792232),
   .insert 0 6 (-45801, -474994, -466020), .insert 0 1 (20811, -418718, -461523),
   .insert 0 1 (148380, -310944, -452911), .insert 0 1 (205366, -262800, -449064),
   .insert 0 2 (1273783, -33152, -608909), .insert 0 1 (1315101, -30008, -617069)]

/-- The drawing at the end of the moves. -/
def doubleTwistEnd : List Point :=
  [(1273783, -33152, -608909), (1315101, -30008, -617069), (2841716, 86128, -918540),
   (2750814, 466535, 3008442), (762104, 141613, 1761031), (751639, 114888, 1725238),
   (744663, 97072, 1701375), (711197, 11608, 1586911), (702151, -11492, 1555972),
   (688583, -46142, 1509564), (993907, -968, 1330229), (1246143, 35768, 1414263),
   (1957029, 187269, -212484), (1314116, -25082, -382295), (1274768, -38078, -392688),
   (308428, -357256, -647924), (209762, -304468, -684513), (143984, -269276, -708906),
   (-101232, -138081, -799841), (-325453, -193408, -214737), (-46378, -419416, -399501),
   (21388, -474296, -444367), (1267444, -1483407, -1269330), (65216, -779172, -326427),
   (-1124109, -201395, -506218), (-144764, 314238, 454711), (651812, 302897, 1133897),
   (743947, 114574, 1548041), (752355, 97386, 1585837), (800000, 0, 1800000), (719078, 50, 1794055),
   (694270, 66, 1792232), (391937, 255, 1770019), (268277, 67489, 563185), (-162969, 68220, 320131),
   (-633524, -339524, -553841), (-145720, -559408, -472765), (-45801, -474994, -466020),
   (20811, -418718, -461523), (148380, -310944, -452911), (205366, -262800, -449064),
   (398366, -99749, -436035)]

set_option maxRecDepth 100000 in
/-- The moves to the drawing of `J(2, -3)` are checked. -/
theorem doubleTwist_run : run doubleTwistSteps (scaleState 1 pairMAtKTurned) = some
    [doubleTwistEnd] :=
  FurtherNotions.WidePolygons.eq_some_of_runsB 100000000 (by decide +kernel)

/-- The vertices of the drawing of `J(2, -3)`. -/
def doubleTwistPoint (i : Fin (41 + 1)) : Point := doubleTwistEnd.getD i (0, 0, 0)

/-- The lower passages in the drawing of `J(2, -3)`. -/
def doubleTwistUnder :
    Fin (Knot.doubleTwistDiagram 2 (-3)).numCrossings →
      Fin (41 + 1) :=
  ![0, 16, 37, 27, 7]

/-- The upper passages in the drawing of `J(2, -3)`. -/
def doubleTwistOver :
    Fin (Knot.doubleTwistDiagram 2 (-3)).numCrossings →
      Fin (41 + 1) :=
  ![13, 39, 20, 5, 30]

/-- The directions at the crossings of the drawing of `J(2, -3)`. -/
def doubleTwistSign :
    Fin (Knot.doubleTwistDiagram 2 (-3)).numCrossings → ℤˣ :=
  ![1, -1, 1, 1, 1]

set_option maxRecDepth 100000 in
/-- The polygon at the end of the moves draws the diagram of `J(2, -3)`. -/
theorem draws_doubleTwist :
    Diagram.IntPolygon.Draws (Knot.doubleTwistDiagram 2 (-3))
      doubleTwistPoint doubleTwistUnder doubleTwistOver doubleTwistSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygon.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  pos := by decide +kernel
  loops := by decide +kernel

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The component left by the blow-down of `pairMAtK` is `J(2, -3)`**, up to direction. -/
theorem isotopicB_or_reverse_pairMAtK {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsRoundedBy (realLink (stateLists 1 pairMAtKTurned)) L)
    (hK : Knot.IsDoubleTwist 2 (-3) K) :
    L.toSphere.IsotopicB K ∨ L.toSphere.IsotopicB K.reverse :=
  StandardDrawing.isotopicB_or_reverse_of_run_doubleTwist draws_doubleTwist
    (l := pairMAtKTurned.getD 0 []) one_pos embedded_pairMAtK_turned doubleTwist_run
    (by rw [show List.ofFn doubleTwistPoint = doubleTwistEnd from by decide +kernel]) hL hK

/-- **Blowing down the circle of `pairMAtK`**: with framings `(1, 0)` it becomes `J(2, -3)`
framed `-1`. -/
theorem fennRourkeEquivalent_pairMAtK (hK : Knot.IsDoubleTwist 2 (-3) K)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : IsRoundedBy (realLink (stateLists 2 pairMAtK)) L) :
    FennRourkeEquivalent (⟨L.toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨K, fun _ => -1⟩ :=
  isBlowDownPosition_pairMAtK.fennRourkeEquivalent_knot (l := pairMAtKTurned.getD 0 []) rfl
    embedded_pairMAtK embedded_pairMAtK_turned_circle
    (fun _ h => isotopicB_or_reverse_pairMAtK h hK) hL (sq_linkingNumber_pairMAtK hL 0)

end Kirby.ExoticTrace.Chain
