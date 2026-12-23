/-
One code for the two positions of S_N.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Basic
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleNJoinDrawings
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# One code for the two positions of `S_N`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.movesRelated_tripleNJoin`: related states.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_tripleNAtD`:
  linking numbers squared.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_tripleNAtC`:
  linking numbers squared.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

set_option maxRecDepth 100000 in
/-- **One code for the two positions of `S_N`**:
framings matched through its passages give related states. -/
theorem movesRelated_tripleNJoin {f f' : Fin 3 → ℤ} (hf : f = ![f' 2, f' 0, f' 1]) :
    MovesRelated tripleNAtD f tripleNAtC f' :=
  MovesRelated.of_runs_draws draws_tripleNJoinLeft draws_tripleNJoinRight
    (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩) ![false, false, true]
    (by decide +kernel) (by decide +kernel) (c := 1000) (by decide) rfl embedded_tripleNAtD
    tripleNJoinLeft_run (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (c' := 1000) (by decide) rfl embedded_tripleNAtC tripleNJoinRight_run
    (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (fun j => by subst hf; fin_cases j <;> rfl)

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `tripleNAtD`. -/
theorem sq_linkingNumber_tripleNAtD {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (hL : IsRoundedBy (realLink (stateLists 3 tripleNAtD)) L) (i : Fin 2) :
    L.linkingNumber i.succ 0 ^ 2 = ![1, 1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 3) (S := tripleNAtD) rfl
    embedded_tripleNAtD tripleNJoinLeft_run draws_tripleNJoinLeft
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `tripleNAtC`. -/
theorem sq_linkingNumber_tripleNAtC {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (hL : IsRoundedBy (realLink (stateLists 3 tripleNAtC)) L) (i : Fin 2) :
    L.linkingNumber i.succ 0 ^ 2 = ![0, 1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 3) (S := tripleNAtC) rfl
    embedded_tripleNAtC tripleNJoinRight_run draws_tripleNJoinRight
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

end Kirby.ExoticTrace.Chain
