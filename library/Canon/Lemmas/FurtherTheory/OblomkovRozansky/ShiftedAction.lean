/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.NormalisedHomology

/-!
# The weight spaces of a shifted action

## Main results

* `FurtherTheory.characterShift_eq_of_smul_character`: if an action of the torus is multiplied by a
  character, its weight spaces are shifted by the character.
-/

namespace FurtherTheory

/-- **The shift of an action of the torus.**  On the shift `q^k t^m V` of `V` an element `(λ, μ)`
acts by `λ^k μ^m` times its action on `V`.  The vectors of weight `i` of the new action are those of
`characterShift (k, m)`. -/
theorem characterShift_eq_of_smul_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ ρ' : Representation ℂ (ℂˣ × ℂˣ) V} {k m : ℤ}
    (h : ∀ (a b : ℂˣ) (v : V), ρ' (a, b) v = (a ^ k * b ^ m) • ρ (a, b) v)
    {W W' : ℤ × ℤ → Submodule ℂ V}
    (hW : ∀ i v, v ∈ W i ↔ ∀ a b : ℂˣ, ρ (a, b) v = (a ^ i.1 * b ^ i.2) • v)
    (hW' : ∀ i v, v ∈ W' i ↔ ∀ a b : ℂˣ, ρ' (a, b) v = (a ^ i.1 * b ^ i.2) • v) :
    characterShift (k, m) (fun i => ModuleCat.of ℂ (W i)) = fun i => ModuleCat.of ℂ (W' i) := by
  funext i
  have : W (i - (k, m)) = W' i := by
    ext v
    refine (hW _ v).trans (Iff.trans (forall₂_congr fun a b => ?_) (hW' i v).symm)
    have e : a ^ i.1 * b ^ i.2 = (a ^ k * b ^ m) * (a ^ (i - (k, m)).1 * b ^ (i - (k, m)).2) := by
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
        add_sub_cancel]
    rw [h, e, mul_smul (a ^ k * b ^ m), smul_left_cancel_iff]
  exact congrArg (fun U : Submodule ℂ V => ModuleCat.of ℂ U) this

end FurtherTheory
