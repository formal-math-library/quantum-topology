/-
One code for the two links left by the circles C.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Basic
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.MiddleJoinDrawings
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# One code for the two links left by the circles `C`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.movesRelated_middleJoin`: related states.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

set_option maxRecDepth 100000 in
/-- **One code for the two links left by the circles `C`**:
framings matched through its passages give related states. -/
theorem movesRelated_middleJoin {f f' : Fin 2 → ℤ} (hf : f = ![f' 0, f' 1]) :
    MovesRelated tripleMAtCTurned f tripleNAtCTurned f' :=
  MovesRelated.of_runs_draws draws_middleJoinLeft draws_middleJoinRight
    (Equiv.refl _) ![true, true]
    (by decide +kernel) (by decide +kernel) (c := 1000) (by decide) rfl embedded_tripleMAtC_turned
    middleJoinLeft_run (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (c' := 1000) (by decide) rfl embedded_tripleNAtC_turned middleJoinRight_run
    (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (fun j => by subst hf; fin_cases j <;> rfl)

end Kirby.ExoticTrace.Chain
