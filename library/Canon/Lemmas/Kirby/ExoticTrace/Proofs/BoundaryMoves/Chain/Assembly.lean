/-
The chain of blow-downs between the two framed knots.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.DoubleTwistRun
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.MiddleJoin
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairMJoin
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairNJoin
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PretzelRun
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleMJoin
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleNJoin
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# The `(-1)`-framed `J(2, -3)` and `P(3, -3, -8)` are Fenn–Rourke equivalent

Two links of three components with framings `(1, 1, 2)` blow down along one circle to the same
link of two components, and along the other to two pairs of framed unknots, which blow down to
`J(2, -3)` and to `P(3, -3, -8)`, framed minus one.

## Main results

* `Kirby.ExoticTrace.Chain.fennRourkeEquivalent_doubleTwist_pretzel`.
-/

open Kirby.DualHandles Knot Metric PolyLink
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace.Chain

/-- The two pairs of framed unknots are related through the two triples. -/
theorem movesRelated_pairMAtK_pairNAtK : MovesRelated pairMAtK ![1, 0] pairNAtK ![1, 0] := by
  have d₁ : MovesRelated tripleMAtD ![1, 2, 1] tripleMAtDTurned ![1, 0] :=
    MovesRelated.of_isBlowDownPosition (T := alphaSquare :: tripleMAtDTurned)
      isBlowDownPosition_tripleMAtD embedded_tripleMAtD embedded_tripleMAtD_turned_circle rfl
      (fun _ h => sq_linkingNumber_tripleMAtD h) (by decide)
  have d₂ : MovesRelated tripleMAtC ![1, 2, 1] tripleMAtCTurned ![2, 0] :=
    MovesRelated.of_isBlowDownPosition (T := alphaSquare :: tripleMAtCTurned)
      isBlowDownPosition_tripleMAtC embedded_tripleMAtC embedded_tripleMAtC_turned_circle rfl
      (fun _ h => sq_linkingNumber_tripleMAtC h) (by decide)
  have d₃ : MovesRelated tripleNAtC ![1, 2, 1] tripleNAtCTurned ![2, 0] :=
    MovesRelated.of_isBlowDownPosition (T := alphaSquare :: tripleNAtCTurned)
      isBlowDownPosition_tripleNAtC embedded_tripleNAtC embedded_tripleNAtC_turned_circle rfl
      (fun _ h => sq_linkingNumber_tripleNAtC h) (by decide)
  have d₄ : MovesRelated tripleNAtD ![1, 1, 2] tripleNAtDTurned ![0, 1] :=
    MovesRelated.of_isBlowDownPosition (T := alphaSquare :: tripleNAtDTurned)
      isBlowDownPosition_tripleNAtD embedded_tripleNAtD embedded_tripleNAtD_turned_circle rfl
      (fun _ h => sq_linkingNumber_tripleNAtD h) (by decide)
  exact (movesRelated_pairMJoin (by decide)).symm |>.trans d₁.symm
    |>.trans (movesRelated_tripleMJoin (by decide)) |>.trans d₂
    |>.trans (movesRelated_middleJoin (by decide)) |>.trans d₃.symm
    |>.trans (movesRelated_tripleNJoin (by decide)).symm |>.trans d₄
    |>.trans (movesRelated_pairNJoin (by decide))

/-- **`J(2, -3)` and `P(3, -3, -8)`, framed minus one, are Fenn–Rourke equivalent.** -/
theorem fennRourkeEquivalent_doubleTwist_pretzel
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (-3) K) (hK' : Knot.IsPretzel [3, -3, -8] K') :
    FennRourkeEquivalent (⟨K, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      ⟨K', fun _ => -1⟩ :=
  MovesRelated.fennRourkeEquivalent_knots movesRelated_pairMAtK_pairNAtK
    (fun _ => fennRourkeEquivalent_pairMAtK hK) (fun _ => fennRourkeEquivalent_pairNAtK hK')

end Kirby.ExoticTrace.Chain

end
