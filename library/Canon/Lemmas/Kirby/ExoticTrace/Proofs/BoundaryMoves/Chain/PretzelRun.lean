/-
The twisted position of the blow-down to P(3, -3, -8), and a drawing of its diagram.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Drawings.Recognition
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.BlownDownKnot
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairNJoin
import Canon.Lemmas.FurtherNotions.WidePolygons

/-!
# The blow-down to `P(3, -3, -8)`

Checked moves carry the component left by blowing down the circle of `pairNAtK` to a drawing of the
diagram of `P(3, -3, -8)`.

## Main definitions and results

* `Kirby.ExoticTrace.Chain.isotopicB_or_reverse_pairNAtK`: the component is that knot up to
  direction.
* `Kirby.ExoticTrace.Chain.fennRourkeEquivalent_pairNAtK`: the blow-down to the framing `-1`.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink Metric
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

/-- The checked moves from `pairNAtKTurned` to a drawing of `P(3, -3, -8)`. -/
def pretzelSteps : List Step :=
  [.delete 0 3, .delete 0 0, .delete 0 0, .delete 0 1, .delete 0 0, .delete 0 1, .delete 0 6,
   .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 5, .delete 0 0, .delete 0 0, .delete 0 2,
   .delete 0 1, .delete 0 3, .delete 0 4, .delete 0 2, .delete 0 0, .delete 0 2, .delete 0 63,
   .delete 0 81, .delete 0 29, .delete 0 61, .delete 0 22, .delete 0 0, .delete 0 0, .delete 0 36,
   .insert 0 70 (9989, 3949, 2175819), .delete 0 1, .delete 0 3, .delete 0 71, .delete 0 66,
   .insert 0 37 (988369, 88370, 2800242), .delete 0 1, .delete 0 23, .delete 0 42, .delete 0 73,
   .delete 0 10, .delete 0 23, .delete 0 55, .insert 0 66 (-371317, -22605, 97493), .delete 0 1,
   .insert 0 22 (358393, 384442, -78725), .delete 0 1, .delete 0 60, .delete 0 23, .delete 0 63,
   .delete 0 40, .delete 0 41, .delete 0 48, .delete 0 21, .insert 0 30 (-759416, -1062729, -75159),
   .delete 0 1, .delete 0 7, .insert 0 27 (1261572, 435723, 862130), .delete 0 1,
   .insert 0 28 (-671133, 188555, -248175), .delete 0 1, .delete 0 15, .delete 0 57, .delete 0 53,
   .delete 0 36, .delete 0 16, .insert 0 5 (578604, 112081, 1400395), .delete 0 1, .delete 0 27,
   .insert 0 40 (246141, 57209, 1779927), .delete 0 1, .delete 0 42,
   .insert 0 8 (407964, -10862, 2341281), .delete 0 1, .delete 0 53,
   .insert 0 10 (355345, 273186, 308717), .delete 0 1, .delete 0 48, .delete 0 14,
   .insert 0 12 (-266192, 22439, 2138148), .delete 0 1, .delete 0 35, .delete 0 38, .delete 0 13,
   .delete 0 29, .delete 0 37, .delete 0 29, .delete 0 38, .delete 0 29, .delete 0 1, .delete 0 4,
   .insert 0 0 (-69908, -1286562, 4163825), .delete 0 1, .delete 0 32, .delete 0 20,
   .insert 0 10 (611236, 8150, 1167241), .delete 0 1, .delete 0 4, .delete 0 22, .delete 0 35,
   .delete 0 27, .delete 0 31, .delete 0 21, .delete 0 32, .delete 0 23,
   .insert 0 19 (280707, -2064, 2215855), .delete 0 1, .delete 0 16,
   .insert 0 0 (527789, 287928, 461277), .delete 0 1, .insert 0 4 (58495, -1087086, 715018),
   .delete 0 1, .delete 0 29, .insert 0 7 (315896, 43025, 1841202), .delete 0 1,
   .insert 0 9 (1117999, -152219, 2754007), .delete 0 1, .delete 0 9, .delete 0 4, .delete 0 21,
   .insert 0 13 (727416, -63281, 3161222), .delete 0 1, .delete 0 0,
   .insert 0 16 (912518, -7514, 2630148), .insert 0 5 (411215, 14386, 1417557), .delete 0 1,
   .delete 0 5, .delete 0 5, .delete 0 15, .insert 0 19 (862326, -70962, 2517592),
   .insert 0 2 (37611, -1035362, 685012), .insert 0 1 (23687, -1000880, 665008),
   .insert 0 1 (-85222, -731155, 508535), .insert 0 1 (-162468, -539843, 397552),
   .insert 0 2 (365434, 371281, 149119), .insert 0 1 (370460, 373969, 149472),
   .insert 0 2 (426409, 301236, 361133), .insert 0 1 (431669, 292896, 384073),
   .insert 0 1 (439186, 280974, 416861), .insert 0 1 (439930, 279796, 420102),
   .insert 0 3 (400515, 17601, 1465115), .insert 0 1 (393381, 19745, 1496820),
   .insert 0 2 (294249, 42259, 1852245), .insert 0 1 (279817, 41749, 1859607),
   .insert 0 1 (181007, 38254, 1910014), .insert 0 1 (136155, 36668, 1932895),
   .insert 0 2 (26821, 9311, 2179781), .insert 0 1 (38405, 8791, 2181427),
   .insert 0 2 (311226, -6246, 2280442), .insert 0 1 (331572, -9034, 2323500),
   .insert 0 1 (402711, -18783, 2474052), .insert 0 1 (407059, -19379, 2483253),
   .insert 0 2 (349600, -317249, 2338832), .insert 0 1 (198818, -418605, 2010625),
   .insert 0 1 (-38231, -577949, 1494641), .insert 0 1 (-209459, -693049, 1121929),
   .insert 0 4 (366155, 374841, -26588), .insert 0 1 (369739, 370409, -2517),
   .insert 0 1 (425939, 300900, 374973), .insert 0 1 (432139, 293232, 416614),
   .insert 0 1 (441896, 281165, 482149), .insert 0 1 (442772, 280081, 488032),
   .insert 0 2 (851098, -21439, 2084217), .insert 0 1 (923746, -57037, 2266529),
   .insert 0 3 (24127, -1035533, 3805190), .insert 0 1 (37171, -1000709, 3755438),
   .insert 0 1 (242343, -452995, 2972940), .insert 0 1 (306075, -282859, 2729871),
   .insert 0 1 (404115, -21136, 2355959), .insert 0 1 (405655, -17026, 2350088),
   .insert 0 2 (331660, -8022, 2309557), .insert 0 1 (311138, -7258, 2301025),
   .insert 0 2 (26957, 7775, 2147373), .insert 0 1 (38269, 10327, 2128409),
   .insert 0 1 (136691, 32524, 1963411), .insert 0 1 (180471, 42398, 1890017),
   .insert 0 2 (280265, 44520, 1740021), .insert 0 1 (293801, 39488, 1724193),
   .insert 0 2 (397549, 14997, 1529112), .insert 0 1 (396347, 22349, 1494366),
   .insert 0 2 (438864, 280326, 382606), .insert 0 1 (440252, 280444, 383834),
   .insert 0 1 (441640, 280564, 385061), .insert 0 1 (443028, 280682, 386289)]

/-- The drawing at the end of the moves. -/
def pretzelEnd : List Point :=
  [(441640, 280564, 385061), (443028, 280682, 386289), (527789, 287928, 461277),
   (1261572, 435723, 862130), (988369, 88370, 2800242), (912518, -7514, 2630148),
   (862326, -70962, 2517592), (58495, -1087086, 715018), (37611, -1035362, 685012),
   (23687, -1000880, 665008), (-85222, -731155, 508535), (-162468, -539843, 397552),
   (-371317, -22605, 97493), (365434, 371281, 149119), (370460, 373969, 149472),
   (378000, 378000, 150000), (426409, 301236, 361133), (431669, 292896, 384073),
   (439186, 280974, 416861), (439930, 279796, 420102), (611236, 8150, 1167241),
   (411215, 14386, 1417557), (400515, 17601, 1465115), (393381, 19745, 1496820),
   (315896, 43025, 1841202), (294249, 42259, 1852245), (279817, 41749, 1859607),
   (181007, 38254, 1910014), (136155, 36668, 1932895), (-266192, 22439, 2138148),
   (26821, 9311, 2179781), (38405, 8791, 2181427), (280707, -2064, 2215855),
   (311226, -6246, 2280442), (331572, -9034, 2323500), (402711, -18783, 2474052),
   (407059, -19379, 2483253), (727416, -63281, 3161222), (349600, -317249, 2338832),
   (198818, -418605, 2010625), (-38231, -577949, 1494641), (-209459, -693049, 1121929),
   (-759416, -1062729, -75159), (-671133, 188555, -248175), (358393, 384442, -78725),
   (366155, 374841, -26588), (369739, 370409, -2517), (425939, 300900, 374973),
   (432139, 293232, 416614), (441896, 281165, 482149), (442772, 280081, 488032),
   (578604, 112081, 1400395), (851098, -21439, 2084217), (923746, -57037, 2266529),
   (1117999, -152219, 2754007), (-69908, -1286562, 4163825), (24127, -1035533, 3805190),
   (37171, -1000709, 3755438), (242343, -452995, 2972940), (306075, -282859, 2729871),
   (404115, -21136, 2355959), (405655, -17026, 2350088), (407964, -10862, 2341281),
   (331660, -8022, 2309557), (311138, -7258, 2301025), (9989, 3949, 2175819),
   (26957, 7775, 2147373), (38269, 10327, 2128409), (136691, 32524, 1963411),
   (180471, 42398, 1890017), (246141, 57209, 1779927), (280265, 44520, 1740021),
   (293801, 39488, 1724193), (400000, 0, 1600000), (397549, 14997, 1529112),
   (396347, 22349, 1494366), (355345, 273186, 308717), (438864, 280326, 382606),
   (440252, 280444, 383834)]

set_option maxRecDepth 100000 in
/-- The moves to the drawing of `P(3, -3, -8)` are checked. -/
theorem pretzel_run : run pretzelSteps (scaleState 1 pairNAtKTurned) = some [pretzelEnd] :=
  FurtherNotions.WidePolygons.eq_some_of_runsB 100000000 (by decide +kernel)

/-- The vertices of the drawing of `P(3, -3, -8)`. -/
def pretzelPoint (i : Fin (78 + 1)) : Point := pretzelEnd.getD i (0, 0, 0)

/-- The lower passages in the drawing of `P(3, -3, -8)`. -/
def pretzelUnder :
    Fin ((Diagram.pretzel [3, -3, -8]).turnBy StandardDrawing.pretzelTurn).numCrossings →
      Fin (78 + 1) :=
  ![8, 52, 0, 10, 45, 16, 38, 60, 33, 66, 27, 71, 22, 77]

/-- The upper passages in the drawing of `P(3, -3, -8)`. -/
def pretzelOver :
    Fin ((Diagram.pretzel [3, -3, -8]).turnBy StandardDrawing.pretzelTurn).numCrossings →
      Fin (78 + 1) :=
  ![56, 5, 49, 40, 13, 47, 58, 35, 63, 30, 68, 25, 74, 18]

/-- The directions at the crossings of the drawing of `P(3, -3, -8)`. -/
def pretzelSign :
    Fin ((Diagram.pretzel [3, -3, -8]).turnBy StandardDrawing.pretzelTurn).numCrossings → ℤˣ :=
  ![-1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1]

set_option maxRecDepth 100000 in
/-- The polygon at the end of the moves draws the diagram of `P(3, -3, -8)`. -/
theorem draws_pretzel :
    Diagram.IntPolygon.Draws ((Diagram.pretzel [3, -3, -8]).turnBy StandardDrawing.pretzelTurn)
      pretzelPoint pretzelUnder pretzelOver pretzelSign where
  horizontal := by decide +kernel
  apart := Diagram.IntPolygon.apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  pos := by decide +kernel
  loops := by decide +kernel

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The component left by the blow-down of `pairNAtK` is `P(3, -3, -8)`**, up to direction. -/
theorem isotopicB_or_reverse_pairNAtK {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsRoundedBy (realLink (stateLists 1 pairNAtKTurned)) L)
    (hK : Knot.IsPretzel [3, -3, -8] K) :
    L.toSphere.IsotopicB K ∨ L.toSphere.IsotopicB K.reverse :=
  StandardDrawing.isotopicB_or_reverse_of_run_pretzel draws_pretzel
    (l := pairNAtKTurned.getD 0 []) one_pos embedded_pairNAtK_turned pretzel_run
    (by rw [show List.ofFn pretzelPoint = pretzelEnd from by decide +kernel]) hL hK

/-- **Blowing down the circle of `pairNAtK`**: with framings `(1, 0)` it becomes `P(3, -3, -8)`
framed `-1`. -/
theorem fennRourkeEquivalent_pairNAtK (hK : Knot.IsPretzel [3, -3, -8] K)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : IsRoundedBy (realLink (stateLists 2 pairNAtK)) L) :
    FennRourkeEquivalent (⟨L.toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨K, fun _ => -1⟩ :=
  isBlowDownPosition_pairNAtK.fennRourkeEquivalent_knot (l := pairNAtKTurned.getD 0 []) rfl
    embedded_pairNAtK embedded_pairNAtK_turned_circle
    (fun _ h => isotopicB_or_reverse_pairNAtK h hK) hL (sq_linkingNumber_pairNAtK hL 0)

end Kirby.ExoticTrace.Chain
