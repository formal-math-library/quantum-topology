/-
The quadratic part of the equation of anti-self-duality with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product

/-!
# Products of one-forms

On a four-manifold let `a` and `b` be one-forms with values in the quaternions.  The operator
`(d*, d⁺)` has the product `(∑ i, a i * b i, (a ∧ b)⁺)` as its quadratic part.

## Main definition

* `FurtherProofs.InstantonKnot.formMul`: the product.

## Main results

* `FurtherProofs.InstantonKnot.formMul_self_zero`, `FurtherProofs.InstantonKnot.formMul_self_succ`:
  its values on the diagonal.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelPairing_formMul`: it is parallel.
-/

open scoped Manifold ContDiff Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of two one-forms, as a value of the operator `(d*, d⁺)`. -/
def formMul : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace :=
  (mapForm 4 ∘ₗ (mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ]).flip).flip.compr₂
    (symbolMap (valueSymbol ℍ[ℝ]) : _ →ₗ[ℝ] _)

theorem formMul_apply (a b : FormSpace) :
    formMul a b = ∑ k, valueSymbol ℍ[ℝ] k (WithLp.toLp 2 fun j => a k * b j) := by
  rw [formMul, LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, symbolMap_apply]
  rfl

theorem formMul_self_zero (a : FormSpace) : formMul a a 0 = ∑ i, a i * a i := by
  simp [formMul_apply, valueSymbol_apply, symbolMatrix, Fin.sum_univ_four]

theorem formMul_self_succ (a : FormSpace) (i : Fin 3) :
    formMul a a i.succ = PropertyP.selfDual (fun j k => ⁅a j, a k⁆) i := by
  fin_cases i <;> simp [formMul_apply, valueSymbol_apply, symbolMatrix, Fin.sum_univ_four,
    PropertyP.selfDual, Ring.lie_def] <;> abel

/-- **The product of one-forms is parallel.** -/
theorem QuaternionBundle.isParallelPairing_formMul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} (F : QuaternionBundle T) :
    IsParallelPairing F.forms F.forms F.values formMul :=
  (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).comp_pairing
    F.isParallelPairing_mul.forms.flip.forms.flip

end FurtherProofs.InstantonKnot
