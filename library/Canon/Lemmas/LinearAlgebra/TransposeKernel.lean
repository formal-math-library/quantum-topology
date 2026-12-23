/-
Vectors orthogonal to the kernel of a transpose.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The image of a matrix and the kernel of its transpose

Over a field a vector which is orthogonal to the kernel of `Bᵀ` is in the image of `B`
(`Matrix.exists_mulVec_eq_of_dotProduct_eq_zero`).
-/

namespace Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- **A vector orthogonal to the kernel of the transpose is in the image.** -/
theorem exists_mulVec_eq_of_dotProduct_eq_zero (B : Matrix m n K) {v : m → K}
    (h : ∀ x, Bᵀ *ᵥ x = 0 → v ⬝ᵥ x = 0) : ∃ c, B *ᵥ c = v := by
  classical
  obtain ⟨g, hg⟩ : dotProductBilin K K v ∈ LinearMap.range Bᵀ.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x hx => h x hx
  refine ⟨fun i => g (Pi.single i 1), funext fun s => ?_⟩
  have hs := LinearMap.congr_fun hg (Pi.single s 1)
  simp only [LinearMap.dualMap_apply, mulVecLin_apply, mulVec_single_one,
    dotProductBilin_apply_apply, dotProduct_single, mul_one] at hs
  rw [← hs]
  conv_rhs => rw [show Bᵀ.col s = ∑ i, B s i • Pi.single i (1 : K) from funext fun i => by
    simp [col, Pi.single_apply]]
  simp [mulVec, dotProduct]

end Matrix
