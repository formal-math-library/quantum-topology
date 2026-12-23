/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The commutator subgroup of the symmetric group `S₅`

The commutator subgroup of `S₅` is the alternating group `A₅`, which is not commutative: its
centre is trivial.

* `HopfPoint.commutator_perm_five_inf_centralizer`: no element of the commutator subgroup of `S₅`
  but the identity commutes with all of the commutator subgroup.
* `HopfPoint.commutator_perm_five_ne_bot`: the commutator subgroup of `S₅` is not trivial.
-/

namespace HopfPoint

/-- The centre of the commutator subgroup of the symmetric group `S₅` is trivial: the
commutator subgroup is the alternating group `A₅`, whose centre is trivial. -/
theorem commutator_perm_five_inf_centralizer :
    commutator (Equiv.Perm (Fin 5)) ⊓
      Subgroup.centralizer (commutator (Equiv.Perm (Fin 5)) : Set (Equiv.Perm (Fin 5))) = ⊥ := by
  have h5 : 5 ≤ Nat.card (Fin 5) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [alternatingGroup.commutator_perm_eq h5]
  refine eq_bot_iff.2 fun x hx => ?_
  have hc : (⟨x, hx.1⟩ : alternatingGroup (Fin 5)) ∈
      Subgroup.center (alternatingGroup (Fin 5)) := by
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.1 hx.2) y y.2)
  rw [alternatingGroup.center_eq_bot (h5.trans' (by norm_num)), Subgroup.mem_bot] at hc
  exact Subgroup.mem_bot.2 (congrArg Subtype.val hc)

/-- The commutator subgroup of the symmetric group `S₅`, the alternating group `A₅`, is not
trivial. -/
theorem commutator_perm_five_ne_bot : commutator (Equiv.Perm (Fin 5)) ≠ ⊥ := by
  have h5 : 5 ≤ Nat.card (Fin 5) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [alternatingGroup.commutator_perm_eq h5]
  intro h
  have hx : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  rw [h, Subgroup.mem_bot] at hx
  revert hx
  decide

end HopfPoint
