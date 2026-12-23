/-
The Jordan type of the standard nilpotent operator of the Springer fibre.
-/
import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Canon.LinearAlgebra.TwoBlockJordanType

/-!
# The Jordan type of the standard nilpotent operator

## Main results

* `Khovanov.hasTwoBlockJordanType_twoBlockNilpotent`: the operator of the Springer fibre on `ℂ²ⁿ`
  has the Jordan type `(n, n)`.
-/

namespace Khovanov

/-- The operator of the Springer fibre has **two Jordan blocks of size `n`**. -/
theorem hasTwoBlockJordanType_twoBlockNilpotent (n : ℕ) :
    Module.End.HasTwoBlockJordanType (twoBlockNilpotent n) n := by
  refine ⟨(EuclideanSpace.basisFun (Fin 2 × Fin n) ℂ).toBasis, fun i j hj => ?_,
    fun i j j' h => ?_⟩ <;> ext ⟨b, k⟩
  · simp [twoBlockNilpotent, Fin.ext_iff, hj]
  · have hk : (k : ℕ) + 1 < n ∧ (k : ℕ) + 1 = j' ↔ k = j := by rw [Fin.ext_iff]; omega
    by_cases h1 : (k : ℕ) + 1 < n <;> by_cases h2 : k = j <;>
      simp_all [twoBlockNilpotent, Fin.ext_iff]

end Khovanov
