import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChordAction
import Canon.Published2.KZ.Connection

/-!
# The operators of the Knizhnik–Zamolodchikov equations

For a tensor `t` in `g ⊗ g` and a `g`-module `V` the proofs let `t` act on two factors of `V^{⊗n}`
through the tensor power of the enveloping algebra (`Canon.FiniteType.KZ.chord`).  For two different
factors this is the official operator `t_ab` of the equations (`Published2.KZ.pairOperator`), for
every tensor and every module; the proofs add the value zero for equal factors, for which the
official operator is not defined.

## Main results

* `chord_eq_pairOperator`: the operators on two different factors agree.
* `chord_self`: the operator of the proofs on equal factors is zero.
-/

open scoped TensorProduct

namespace Published2.Links.KZChord

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

/-- On two different factors the operator of the proofs is the official one. -/
theorem chord_eq_pairOperator (t : g ⊗[ℂ] g) {a b : Fin n} (h : a ≠ b) :
    Canon.FiniteType.KZ.chord V t a b = Published2.KZ.pairOperator V t a b h := by
  rw [Canon.FiniteType.KZ.chord, if_neg h, Published2.KZ.pairOperator]
  induction t with
  | zero => simp [_root_.KZ.leg]
  | add s s' hs hs' => rw [map_add, map_add, hs, hs', _root_.KZ.leg, _root_.KZ.leg, _root_.KZ.leg,
      map_add]
  | tmul x y =>
    rw [Canon.FiniteType.EnvelopingPower.placeTwo_tmul, map_mul, Canon.FiniteType.KZ.placeAction,
      Canon.FiniteType.EnvelopingPower.lift_leg, Canon.FiniteType.EnvelopingPower.lift_leg]
    rfl

/-- On equal factors the operator of the proofs is zero. -/
theorem chord_self (t : g ⊗[ℂ] g) (a : Fin n) : Canon.FiniteType.KZ.chord V t a a = 0 := by
  rw [Canon.FiniteType.KZ.chord, if_pos rfl, map_zero]

end Published2.Links.KZChord
