/-
One code for S_N blown down along D and the position of L_N.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Basic
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairNJoinDrawings
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# One code for `S_N` blown down along `D` and the position of `L_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.movesRelated_pairNJoin`: related states.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_pairNAtK`:
  linking numbers squared.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

set_option maxRecDepth 100000 in
/-- **One code for `S_N` blown down along `D` and the position of `L_N`**:
framings matched through its passages give related states. -/
theorem movesRelated_pairNJoin {f f' : Fin 2 → ℤ} (hf : f = ![f' 1, f' 0]) :
    MovesRelated tripleNAtDTurned f pairNAtK f' :=
  MovesRelated.of_runs_draws draws_pairNJoinLeft draws_pairNJoinRight
    (Equiv.swap 0 1) ![false, false]
    (by decide +kernel) (by decide +kernel) (c := 1000) (by decide) rfl embedded_tripleNAtD_turned
    pairNJoinLeft_run (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (c' := 1000) (by decide) rfl embedded_pairNAtK pairNJoinRight_run
    (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (fun j => by subst hf; fin_cases j <;> rfl)

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `pairNAtK`. -/
theorem sq_linkingNumber_pairNAtK {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : IsRoundedBy (realLink (stateLists 2 pairNAtK)) L) (i : Fin 1) :
    L.linkingNumber i.succ 0 ^ 2 = ![1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 2) (S := pairNAtK) rfl
    embedded_pairNAtK pairNJoinRight_run draws_pairNJoinRight
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

end Kirby.ExoticTrace.Chain
