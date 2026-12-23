import Canon.Lemmas.NilHecke.SmallPlus.RootArith
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Symmetric quantum integers and balanced quantum integers

The proofs on the small quantum group use the quantum integers `NilHecke.SmallPlus.symInt q m` of
the natural numbers and their factorials `NilHecke.SmallPlus.symFact q n`; the official notions are
`balancedInt q i`, for all integers, and `balancedFactorial q n`.

## Main results

* `Published2.Links.NilHecke.symInt_eq_balancedInt`: the quantum integers agree.
* `Published2.Links.NilHecke.balancedInt_eq_sign_mul_symInt`: so the official one of any integer is,
  up to its sign, that of its absolute value.
* `Published2.Links.NilHecke.symFact_eq_balancedFactorial`: the quantum factorials agree.
-/

namespace Published2.Links.NilHecke

open _root_.NilHecke.SmallPlus

variable {R : Type*} [CommRing R]

/-- For every unit `q` of a commutative ring and every natural number `m`, the quantum integer
`symInt q m` is the balanced quantum integer `[m]`. -/
theorem symInt_eq_balancedInt (q : Rˣ) (m : ℕ) : symInt q m = balancedInt q m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [balancedInt]
  · simp [symInt, balancedInt, Int.sign_natCast_of_ne_zero hm.ne']

/-- The balanced quantum integer `[i]` of any integer `i` is the quantum integer `symInt` of its
absolute value, with the sign of `i`. -/
theorem balancedInt_eq_sign_mul_symInt (q : Rˣ) (i : ℤ) :
    balancedInt q i = (i.sign : R) * symInt q i.natAbs :=
  rfl

/-- For every unit `q` of a commutative ring and every natural number `n`, the quantum factorial
`symFact q n` is the balanced quantum factorial `[n]!`. -/
theorem symFact_eq_balancedFactorial (q : Rˣ) (n : ℕ) : symFact q n = balancedFactorial q n :=
  Finset.prod_congr rfl fun k _ => by exact_mod_cast symInt_eq_balancedInt q (k + 1)

end Published2.Links.NilHecke
