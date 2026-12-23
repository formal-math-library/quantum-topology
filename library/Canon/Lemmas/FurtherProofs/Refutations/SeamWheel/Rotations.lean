/-
The Lie algebra of rotations in a basis.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Trace
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelOrder

/-!
# The Lie algebra of rotations

The vectors of space with the cross product are the Lie algebra of rotations.  Its structure
constants are the signs of permutations, and it is unimodular.

## Main result

* `FurtherProofs.SeamWheel.exists_rotations`: a unimodular Lie algebra with these structure
  constants.
-/

open Matrix Module

namespace FurtherProofs.SeamWheel

/-- **The Lie algebra of rotations.** -/
theorem exists_rotations : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤)
    (b : Basis (Fin 3) ℝ 𝔤), (∀ i j k, b.repr ⁅b j, b k⁆ i = letterSign i j k) ∧
      ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0 := by
  let _ : LieRing (Fin 3 → ℝ) := Cross.lieRing
  let _ : LieAlgebra ℝ (Fin 3 → ℝ) := { Pi.module _ _ _ with lie_smul := fun c x => map_smul _ c }
  refine ⟨Fin 3 → ℝ, inferInstance, inferInstance, Pi.basisFun ℝ (Fin 3), fun i j k => ?_,
    fun x => ?_⟩
  · show ((Pi.basisFun ℝ (Fin 3)) j ⨯₃ (Pi.basisFun ℝ (Fin 3)) k) i = _
    rw [cross_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [letterSign]
  · rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)), Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    show (x ⨯₃ (Pi.basisFun ℝ (Fin 3)) 0) 0 + (x ⨯₃ (Pi.basisFun ℝ (Fin 3)) 1) 1 +
      (x ⨯₃ (Pi.basisFun ℝ (Fin 3)) 2) 2 = 0
    simp [cross_apply]

end FurtherProofs.SeamWheel

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
