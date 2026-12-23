import Canon.Lemmas.CubicCode.CurveQuotient
import Canon.Quantum.CubicCode.TorusRing

/-!
# The period ideal of the cubic code

On the torus of side `L` the patterns of the cubic code are the elements of the ring
`Quantum.CubicCode.torusRing L`, the polynomials in three variables over the field with two elements
modulo the relations `x ^ L = y ^ L = z ^ L = 1`. The ideal `CubicCode.periodIdeal L` of the
polynomial ring consists of the polynomials that these relations make zero.

## Main results

* `Published.Links.CubicCode.periodIdeal_eq_ker`: the ideal is the kernel of the quotient map onto
  the ring of the torus.
* `Published.Links.CubicCode.quotientPeriodIdealEquiv`: the ring of the torus is the quotient by the
  ideal.
-/

namespace Published.Links.CubicCode

open MvPolynomial

/-- The ideal `CubicCode.periodIdeal L` is the kernel of the quotient map from the polynomials in
three variables over the field with two elements onto `Quantum.CubicCode.torusRing L`. -/
theorem periodIdeal_eq_ker (L : ℕ) :
    _root_.CubicCode.periodIdeal L =
      RingHom.ker (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) (Quantum.CubicCode.torusRing L)) :=
  Ideal.mk_ker.symm

/-- The quotient of the polynomial ring by `CubicCode.periodIdeal L` is the ring
`Quantum.CubicCode.torusRing L` of the torus, as an algebra over the polynomials. -/
noncomputable def quotientPeriodIdealEquiv (L : ℕ) :
    (MvPolynomial (Fin 3) (ZMod 2) ⧸ _root_.CubicCode.periodIdeal L)
      ≃ₐ[MvPolynomial (Fin 3) (ZMod 2)] Quantum.CubicCode.torusRing L :=
  Ideal.quotientEquivAlgOfEq _ rfl

end Published.Links.CubicCode
