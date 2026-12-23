/-
The quantum integers and the generic parameters of the seminormal forms.
-/
import Canon.Lemmas.Hecke.Seminormal.QInt
import Canon.Published.Hecke.QuantumInteger

/-!
# Quantum integers and generic parameters of the seminormal forms

The seminormal forms of the Hecke algebras of type `A` are built with the quantum integers
`HeckeAlgebraB.Seminormal.qInt` at parameters that satisfy `HeckeAlgebraB.Seminormal.IsGeneric`.

## Main results

* `Published.Links.SeminormalQInt.qInt_eq_quantumInteger`: the quantum integers are
  `Published.Hecke.quantumInteger`.
* `Published.Links.SeminormalQInt.isGeneric_iff`: the generic parameters are those of
  `Published.Hecke.IsGeneric`.
-/

namespace Published.Links.SeminormalQInt

variable {K : Type*} [Field K]

/-- The quantum integers `HeckeAlgebraB.Seminormal.qInt` are the quantum integers
`Published.Hecke.quantumInteger`, for all field elements and all integers. -/
theorem qInt_eq_quantumInteger (q : K) (d : ℤ) :
    HeckeAlgebraB.Seminormal.qInt q d = Hecke.quantumInteger q d := by
  by_cases hq : q = 1 <;> simp [HeckeAlgebraB.Seminormal.qInt, Hecke.quantumInteger, hq]

/-- A field element is generic in the sense of `HeckeAlgebraB.Seminormal.IsGeneric` exactly when it
is generic in the sense of `Published.Hecke.IsGeneric`. -/
theorem isGeneric_iff (q : K) :
    HeckeAlgebraB.Seminormal.IsGeneric q ↔ Hecke.IsGeneric q := by
  simp only [HeckeAlgebraB.Seminormal.IsGeneric, Hecke.IsGeneric, qInt_eq_quantumInteger]

end Published.Links.SeminormalQInt
