/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.ScreeningOperator
import Canon.Lemmas.QuantumAffine.StringExponent
import Canon.Published2.QCharacter.Monomials

/-!
# Monomials of q-characters

The proofs on q-characters have their own monomials of strings, which are
`Published2.QCharacter.stringMonomial`, and their own sums of symbols, by which the official
screening operator `QuantumGroup.QuantumAffine.screeningOperator` multiplies the monomials.

## Main results

* `Published2.Links.CharacterMonomial.stringExponent_eq`: the monomials of strings agree.
* `Published2.Links.CharacterMonomial.screeningSum_eq`: the sums of symbols are those of the
  screening operator.
-/

namespace Published2.Links.CharacterMonomial

/-- **The monomials of strings agree.** For every field `K`, every step `r` and node `i`, every
length `k` and every first point `a`, the exponent vector `QuantumAffine.stringExponent` is
`Published2.QCharacter.stringMonomial`. -/
theorem stringExponent_eq {K I : Type*} [Field K] (r : Kˣ) (i : I) (k : ℕ) (a : Kˣ) :
    QuantumAffine.stringExponent r i k a = QCharacter.stringMonomial r i k a :=
  rfl

open AddMonoidAlgebra QuantumGroup QuantumGroup.QuantumAffine in
/-- **The sums of symbols are those of the screening operator.** The proofs attach to the exponents
`n` of a monomial `∏ Y_{i,a} ^ n a` in the variables of one node `i` the sum `∑ n a • S_{i,a}`. It is
the value of the screening operator `S_i` on this monomial, divided by the monomial. -/
theorem screeningSum_eq {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)
    (n : Unit × ℂˣ →₀ ℤ) :
    screeningSum C q i n =
      (single (-n.mapDomain fun x => (i, x.2)) 1 : QCharacterRing I) •
        screeningOperator C q i (single (n.mapDomain fun x => (i, x.2)) 1) := by
  rw [screeningOperator_single, one_smul, smul_smul, single_mul_single, neg_add_cancel, one_mul,
    ← AddMonoidAlgebra.one_def, one_smul]
  congr 1
  ext ⟨_, a⟩
  have hi : Function.Injective fun x : Unit × ℂˣ => (i, x.2) :=
    fun _ _ h => Prod.ext rfl (congrArg Prod.snd h :)
  exact (Finsupp.mapDomain_apply hi n ((), a)).symm

end Published2.Links.CharacterMonomial
