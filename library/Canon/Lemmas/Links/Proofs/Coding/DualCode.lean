import Canon.Lemmas.Quantum.NLTS.LocalCode.Expansion
import Canon.Published.Coding.DualCode
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Check matrices of mutually dual codes

Two matrices are check matrices of mutually dual codes when the code with the second check matrix is
the dual of the code with the first. For matrices with finitely many rows this can be said without
the dual code: the rows of the two matrices are orthogonal, and the rows of each matrix span the
code of which the other one is a check matrix.

## Main results

* `Published.Links.DualCode.isDualPair_iff`: the two descriptions agree.
-/

open Matrix Quantum.NLTS Published.Coding

namespace Published.Links.DualCode

variable {F ι m k : Type*} [Field F] [Fintype ι] [Fintype m] [Fintype k]

/-- A word that is orthogonal to the code with the check matrix `H` is a linear combination of the
rows of `H`. -/
theorem exists_transpose_mulVec_eq {H : Matrix m ι F} {v : ι → F}
    (h : ∀ u, H *ᵥ u = 0 → u ⬝ᵥ v = 0) : ∃ y, Hᵀ *ᵥ y = v := by
  classical
  have hv : dotProductEquiv F ι v ∈ LinearMap.range H.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun u hu => (dotProduct_comm v u).trans (h u hu)
  obtain ⟨φ, hφ⟩ := hv
  obtain ⟨y, rfl⟩ := (dotProductEquiv F m).surjective φ
  refine ⟨y, (dotProductEquiv F ι).injective (hφ ▸ LinearMap.ext fun u => ?_)⟩
  simp [dotProduct_mulVec, mulVec_transpose]

/-- For matrices with finitely many rows, `Quantum.NLTS.IsDualPair H K` holds if and only if
`Published.Coding.IsDualCheckPair H K` does. -/
theorem isDualPair_iff {H : Matrix m ι F} {K : Matrix k ι F} :
    IsDualPair H K ↔ IsDualCheckPair H K := by
  constructor
  · intro h
    ext v
    refine ⟨fun hv u hu => ?_, fun hv => funext fun j => hv _ ?_⟩
    · obtain ⟨y, rfl⟩ := h.exists_of_mulVec_eq_zero' v hv
      have hu : H *ᵥ u = 0 := hu
      change u ⬝ᵥ Hᵀ *ᵥ y = 0
      rw [dotProduct_mulVec, vecMul_transpose, hu, zero_dotProduct]
    · exact funext fun i => congrFun (congrFun h.mul_transpose i) j
  · intro h
    have hK (v : ι → F) : K *ᵥ v = 0 ↔ ∀ u, H *ᵥ u = 0 → u ⬝ᵥ v = 0 := SetLike.ext_iff.1 h v
    refine ⟨Matrix.ext fun i j => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have hi : K *ᵥ H i = 0 := (hK _).2 fun u hu => (dotProduct_comm _ _).trans (congrFun hu i)
      exact (dotProduct_comm _ _).trans (congrFun hi j)
    · exact exists_transpose_mulVec_eq fun u hu => (dotProduct_comm _ _).trans ((hK u).1 hu v hv)
    · exact exists_transpose_mulVec_eq ((hK v).1 hv)

end Published.Links.DualCode
