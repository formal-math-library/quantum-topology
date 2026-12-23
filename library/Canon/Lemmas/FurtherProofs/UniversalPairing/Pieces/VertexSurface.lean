/-
Large subgroups from free subgroups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Large subgroups from free subgroups

A subgroup with two elements that generate a free group on them is large.  So the group of a closed
oriented surface is large as soon as it is not commutative.

## Main results

* `UniversalPairing.isLarge_of_injective_lift`
-/

open Equiv
open scoped commutatorElement

namespace UniversalPairing

variable {G : Type*} [Group G]

set_option maxRecDepth 4000 in
/-- **Free groups of rank two are large.** -/
theorem isLarge_of_injective_lift {K : Subgroup G} {a b : G} (ha : a ∈ K) (hb : b ∈ K)
    (hab : Function.Injective (FreeGroup.lift ![a, b])) : IsLarge K := by
  refine ⟨a, ha, b, hb, b * a, mul_mem hb ha, a, ha, fun h => ?_⟩
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  have h1 : Commute ⁅x ^ 2, y ^ 2⁆ ⁅(y * x) ^ 2, x ^ 2⁆ := hab (by
    simpa [x, y, map_commutatorElement] using h.eq)
  have h2 := h1.map (FreeGroup.lift
    ![swap (0 : Fin 5) 1 * swap 1 2, swap 2 3 * swap 3 4])
  simp only [map_commutatorElement, map_mul, map_pow, FreeGroup.lift_apply_of, x, y] at h2
  exact absurd h2.eq (by decide)

end UniversalPairing
