/-
Involutivity of the bracket and the cobracket of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Compatibility

/-!
# Involutivity

The loop split off by the self-intersection map, acting on the element left, gives zero.  So the
bracket of the two loops of the cobracket is zero.

## Main result

* `GoldmanTuraev.Gap.classBracket_classCobracket`: `[·, ·] ∘ δ = 0`.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]


variable (K) in
/-- The loop split off by `μ` acting on the element left. -/
def selfAction (g : FreeGroup (Fin n)) : FreeGroup (Fin n) →₀ K :=
  spread K (fun m => classAction K m.1 m.2) (selfIntersection K g)

variable [CharZero K]

/-- A generator passes through the self-action. -/
theorem selfAction_of_mul (i : Fin n) (h : FreeGroup (Fin n)) :
    selfAction K (of i * h) = push K (fun q => of i * q) (selfAction K h) := by
  have e := congrArg (push K fun q : FreeGroup (Fin n) × FreeGroup (Fin n) => q.1 * q.2)
    (selfIntersection_action (K := K) i h)
  simp only [selfAction, selfIntersection_mul, selfIntersection_of, joinTerm, classAction_of_left,
    classAction_one_left, classAction_one_right, classAction_mul, splitLoop_eq, loopL_eq,
    map_add, map_sub, map_neg, map_smul, map_zero, spread_push, push_spread, spread_single,
    spread_add, one_smul, zero_add, sub_zero, smul_add, smul_sub, smul_zero]
  simp only [classAction_mk, map_add, map_sub, map_smul, smul_add, smul_sub, push_spread,
    push_push, push_single, Function.comp_def, mul_one, one_mul] at e ⊢
  linear_combination (norm := module) e

/-- Every element passes through the self-action. -/
theorem selfAction_mul (g : FreeGroup (Fin n)) :
    ∀ h, selfAction K (g * h) = push K (fun q => g * q) (selfAction K h) := by
  induction g using FreeGroup.induction_on with
  | C1 => intro h; rw [one_mul, push_id K _ one_mul]
  | of i => exact selfAction_of_mul i
  | inv_of i _ =>
    intro h
    have e := congrArg (push K fun q => (of i)⁻¹ * q)
      (selfAction_of_mul (K := K) i ((of i)⁻¹ * h))
    rw [mul_inv_cancel_left, push_push,
      push_id K ((fun q => (of i)⁻¹ * q) ∘ fun q => of i * q) fun q => inv_mul_cancel_left _ q] at e
    exact e.symm
  | mul a b ha hb =>
    intro h
    rw [mul_assoc, ha, hb, push_push]
    exact push_congr (fun q => (mul_assoc a b q).symm) _

/-- The self-action is zero. -/
theorem selfAction_eq_zero (g : FreeGroup (Fin n)) : selfAction K g = 0 := by
  rw [← mul_one g, selfAction_mul, selfAction, selfIntersection_one, map_zero, map_zero]

/-- **Involutivity.** -/
theorem classBracket_classCobracket (c : ConjClasses (FreeGroup (Fin n))) :
    spread K (fun p => classBracket K p.1 p.2) (classCobracket K c) = 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have e := congrArg (push K ConjClasses.mk) (selfAction_eq_zero (K := K) g)
  simp only [selfAction, push_spread, map_zero] at e
  have hs : ∀ m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n),
      classBracket K (ConjClasses.mk m.2) m.1 = -classBracket K m.1 (ConjClasses.mk m.2) := fun m =>
    classBracket_swap m.1 (ConjClasses.mk m.2)
  rw [classCobracket_eq_selfIntersection]
  simp only [map_add, map_sub, map_neg, spread_push, spread_single, one_smul, hs, spread_neg,
    classBracket_eq_classAction, classAction_one_left, classAction_one_right, map_zero]
  linear_combination (norm := module) (-2 : K) • e

end GoldmanTuraev.Gap

end
