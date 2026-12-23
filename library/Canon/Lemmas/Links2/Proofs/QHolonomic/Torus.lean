import Canon.Lemmas.Links2.Proofs.QuantumTorus.TwoVariables

/-!
# Multiples of monomials in the quantum torus of the proofs

Every element of the quantum torus of the proofs is a sum of multiples of the monomials
`M ^ a * L ^ b`.

## Main results

* `Published2.Links.QHolonomic.smul_monomial`: a multiple of a monomial as a term `r M ^ a * L ^ b`.
* `Published2.Links.QHolonomic.torus_induction`: induction on sums of multiples of monomials.
* `Published2.Links.QHolonomic.weylEquiv_symm_smul_monomial`: the official elements that correspond
  to them.
-/

open LaurentPolynomial SkewMonoidAlgebra

namespace Published2.Links.QHolonomic

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- A multiple of a monomial of the quantum torus, by its coefficient and the power of `L`. -/
theorem smul_monomial (r : R) (a b : ℤ) :
    r • Canon.QuantumTorus.monomial q a b = single (Canon.QShift.of q b) (C r * T a) := by
  rw [Canon.QuantumTorus.monomial, Canon.QuantumTorus.term, smul_single,
    LaurentPolynomial.smul_eq_C_mul]

/-- A property of all multiples of monomials that passes to sums holds on the quantum torus. -/
theorem torus_induction {p : Canon.QuantumTorus R q → Prop} (x : Canon.QuantumTorus R q)
    (add : ∀ x y, p x → p y → p (x + y))
    (monomial : ∀ (r : R) (a b : ℤ), p (r • Canon.QuantumTorus.monomial q a b)) : p x := by
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => simpa using monomial 0 0 0
  | single g a =>
    induction a using LaurentPolynomial.induction_on' with
    | add a a' h h' => rw [SkewMonoidAlgebra.single_add]; exact add _ _ h h'
    | C_mul_T n r => exact smul_monomial r n g.exp ▸ monomial r n g.exp
  | add x y hx hy => exact add x y hx hy

/-- The official element that corresponds to a multiple of a monomial. -/
theorem weylEquiv_symm_smul_monomial (t : Rˣ) (r : R) (a b : ℤ) :
    (QuantumTorus.weylEquiv t).symm (r • Canon.QuantumTorus.monomial (t ^ 2) a b) =
      r • ((t ^ (-(a * b)) : Rˣ) : R) • Skein.QuantumTorus.e t Skein.detForm (b, a) := by
  rw [map_smul, ← QuantumTorus.weylEquiv_smul_e, AlgEquiv.symm_apply_apply]

end Published2.Links.QHolonomic
