import Canon.Lemmas.Lie.Sl2AdTrace
import Canon.Lemmas.Lie.Sl2TraceForm
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# The basis `h, e, f` of `sl₂`, its dual for the trace form, and the defining representation

The coordinates `x ↦ (x₀₀, x₀₁, x₁₀)` of `sl₂` give the basis `h, e, f`. For the trace form
`(x, y) ↦ tr (x y)` its dual basis is `h / 2, f, e`. The inclusion of `sl₂` in the `2 × 2`
matrices extends to the enveloping algebra: the defining representation.
-/

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The basis `h, e, f` of `sl₂`. -/
noncomputable def hefBasis : Module.Basis (Fin 3) K (sl (Fin 2) K) :=
  Module.Basis.ofEquivFun slTwoCoords

/-- The vectors of the basis `hefBasis` are `h`, `e`, `f`. -/
theorem coe_hefBasis : (hefBasis (K := K) : Fin 3 → sl (Fin 2) K) = ![h K, e K, f K] := by
  funext k
  apply Subtype.ext
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [hefBasis, slTwoCoords, h, e, f, val_singleSubSingle, val_single]

/-- The dual of the basis `h, e, f` for the trace form is `h / 2, f, e`. -/
theorem dualBasis_hefBasis [CharZero K] :
    (traceForm K).dualBasis (nondegenerate_traceForm K) hefBasis =
      ![(2 : K)⁻¹ • h K, f K, e K] :=
  (LinearMap.BilinForm.dualBasis_eq_iff (nondegenerate_traceForm K) hefBasis _).2 (by
    intro i j
    rw [coe_hefBasis]
    fin_cases i <;> fin_cases j <;>
      simp [traceForm_apply, h, e, f, val_singleSubSingle, val_single])

/-- The evaluation of `U(sl₂)` in the defining representation. -/
noncomputable def evalDefining :
    UniversalEnvelopingAlgebra K (sl (Fin 2) K) →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  UniversalEnvelopingAlgebra.lift K (sl (Fin 2) K).incl

/-- The defining representation sends an element of `sl₂` to its matrix. -/
theorem evalDefining_ι (x : sl (Fin 2) K) :
    evalDefining (UniversalEnvelopingAlgebra.ι K x) = x.val :=
  UniversalEnvelopingAlgebra.lift_ι_apply K _ x

/-- The matrix of `h`. -/
theorem val_h : (h K).val = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h, val_singleSubSingle]

/-- The matrix of `e`. -/
theorem val_e : (e K).val = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e, val_single]

/-- The matrix of `f`. -/
theorem val_f : (f K).val = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f, val_single]

/-- The matrix of `h / 2`. -/
theorem val_half_h : ((2 : K)⁻¹ • h K).val = !![2⁻¹, 0; 0, -2⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h, val_singleSubSingle]

end Sl2Chevalley

end LieAlgebra
