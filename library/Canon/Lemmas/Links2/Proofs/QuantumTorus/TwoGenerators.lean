import Canon.Lemmas.Links2.Proofs.QuantumTorus.TwoVariables
import Canon.Lemmas.Links2.QuantumTorus.TwoVariable
import Canon.Published2.QuantumTorus.MonomialBasis

/-!
# The generators of the quantum torus in two variables

The proofs build the quantum torus with the relation `L M = q M L` as a skew monoid algebra,
`Canon.QuantumTorus R q`. The official one is `Published2.QuantumTorus.TwoVariable R q`. They are
isomorphic, for every unit `q` of every commutative ring `R`, by an isomorphism that carries the
official generators `L` and `M` to those of the proofs and the official element `a(M) L ^ k` to the
one of the proofs, for every Laurent polynomial `a`. The basis of the monomials `M ^ a L ^ b` in the
proofs is the official basis of monomials, for the form `((a, b), (c, d)) ↦ b * c`.

## Main statements

* `Published2.Links.QuantumTorus.twoVariableEquiv`: the isomorphism.
* `Published2.Links.QuantumTorus.twoVariableEquiv_L`,
  `Published2.Links.QuantumTorus.twoVariableEquiv_M`: the generators.
* `Published2.Links.QuantumTorus.twoVariableEquiv_term`: the elements `a(M) L ^ k`.
* `Published2.Links.QuantumTorus.map_monomialBasis_shiftForm`: the basis of monomials.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Published2.Links.QuantumTorus

open Published2.QuantumTorus (TwoVariable)

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The official quantum torus in two variables is isomorphic to the one of the proofs, at every
unit `q` of every commutative ring. -/
def twoVariableEquiv : TwoVariable R q ≃ₐ[R] Canon.QuantumTorus R q :=
  equivOfBasis ((Canon.QuantumTorus.monomialBasis q).reindex (Equiv.prodComm ℤ ℤ))
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Prod.mk_add_mk, Canon.QuantumTorus.monomialBasis_apply,
        Canon.QuantumTorus.monomial_mul_monomial, TwoVariable.form_apply])
    (by
      rw [Module.Basis.reindex_apply]
      exact (Canon.QuantumTorus.monomialBasis_apply q 0 0).trans
        (Canon.QuantumTorus.monomial_zero_zero q))

/-- The official basis vector of `(a, b)`, which is `M ^ b L ^ a`, goes to the monomial
`M ^ b L ^ a` of the proofs. -/
theorem twoVariableEquiv_e (a b : ℤ) :
    twoVariableEquiv q (Skein.QuantumTorus.e q _ (a, b)) = Canon.QuantumTorus.monomial q b a := by
  refine (equivOfBasis_e _ _ _ _).trans ?_
  rw [Module.Basis.reindex_apply]
  exact Canon.QuantumTorus.monomialBasis_apply q b a

/-- The isomorphism carries the official generator `L` to the generator `L` of the proofs. -/
theorem twoVariableEquiv_L :
    twoVariableEquiv q (TwoVariable.L q : TwoVariable R q) = Canon.QuantumTorus.L q :=
  twoVariableEquiv_e q 1 0

/-- The isomorphism carries the official generator `M` to the generator `M` of the proofs. -/
theorem twoVariableEquiv_M :
    twoVariableEquiv q (TwoVariable.M q : TwoVariable R q) = Canon.QuantumTorus.M q :=
  twoVariableEquiv_e q 0 1

/-- The isomorphism carries the official element `a(M) L ^ k` to the element `a(M) L ^ k` of the
proofs, for every Laurent polynomial `a` and every integer `k`. -/
theorem twoVariableEquiv_term (a : R[T;T⁻¹]) (k : ℤ) :
    twoVariableEquiv q (TwoVariable.term q a k) = Canon.QuantumTorus.term q a k := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [TwoVariable.term_add, map_add, ha, hb]
    exact (SkewMonoidAlgebra.single_add _ a b).symm
  | C_mul_T n r =>
    rw [TwoVariable.term_C_mul_T, map_smul, twoVariableEquiv_e, ← smul_eq_C_mul]
    exact SkewMonoidAlgebra.smul_single _ _ _

/-- The official based quantum torus of `ℤ × ℤ` with the form `((a, b), (c, d)) ↦ b * c` is
isomorphic to the quantum torus of the proofs. -/
def shiftTorusEquiv : Skein.BasedQuantumTorus R q shiftForm ≃ₐ[R] Canon.QuantumTorus R q :=
  monomialEquiv q

/-- The official basis of monomials of the quantum torus of `ℤ × ℤ` with the form
`((a, b), (c, d)) ↦ b * c` is the basis of the monomials `M ^ a L ^ b` of the proofs. -/
theorem map_monomialBasis_shiftForm :
    (Published2.QuantumTorus.monomialBasis q shiftForm).map (shiftTorusEquiv q).toLinearEquiv =
      (Canon.QuantumTorus.monomialBasis q : Module.Basis (ℤ × ℤ) R _) := by
  refine Module.Basis.eq_of_apply_eq fun ⟨a, b⟩ => ?_
  rw [Module.Basis.map_apply, Canon.QuantumTorus.monomialBasis_apply, ← monomialEquiv_e]
  exact congrArg (shiftTorusEquiv q) (Skein.QuantumTorus.basis_apply (a, b))

end Published2.Links.QuantumTorus
