/-
The comultiplication of the integral form of Lusztig's algebra `f`, in the form used for the
homomorphism `γ` of Khovanov and Lauda.
-/
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.QuantumGroup.LusztigIntegral.Comul

/-!
# The integral form `A_f`: its comultiplication

Lusztig's integral form `A_f` of the algebra `f` of a Cartan datum is free over
`ℤ[q, q⁻¹]`, so its tensor square over `ℤ[q, q⁻¹]` embeds in that of `f` over `ℚ(q)`, and
Lusztig's map `r` restricts to a comultiplication of `A_f`.  Here this is stated for the Cartan
datum of a graph, in the form in which the comparison of `γ` with the comultiplications uses
it.

## Main results

* `KLRAlgebra.exists_isComulInt`: Lusztig's map `r` restricts to a comultiplication of `A_f`.
-/

universe u

open scoped TensorProduct

namespace KLRAlgebra

open QuantumGroup

/-- Lusztig's map `r` of the algebra `f` of a graph restricts to a comultiplication of the
integral form `A_f`. -/
theorem exists_isComulInt {I : Type u} (G : SimpleGraph I) :
    ∃ Δ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →ₗ[laurentSubalgebra ℤ ℚ]
        LusztigAlgebraB.integralForm (graphCartanDatum G) ⊗[laurentSubalgebra ℤ ℚ]
          LusztigAlgebraB.integralForm (graphCartanDatum G), IsComulInt G Δ' :=
  LusztigAlgebraB.exists_comulInt_eq_sum (graphCartanDatum G)

end KLRAlgebra
