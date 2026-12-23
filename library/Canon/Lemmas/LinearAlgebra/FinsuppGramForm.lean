import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The bilinear form on a free module with a given Gram matrix

For a matrix `M` over a commutative ring `R`, indexed by a possibly infinite type `I`,
`Matrix.finsuppBilinForm M` is the bilinear form on the free module `I →₀ R` whose values on pairs
of basis vectors are the entries of `M`. It serves to write down examples of forms on root lattices.
-/

namespace Matrix

variable {I R : Type*} [CommRing R]

/-- The bilinear form on `I →₀ R` with `⟨single i 1, single j 1⟩ = M i j`. -/
noncomputable def finsuppBilinForm (M : Matrix I I R) : LinearMap.BilinForm R (I →₀ R) :=
  Finsupp.linearCombination R fun i => Finsupp.linearCombination R fun j => M i j

/-- The form with Gram matrix `M` sends `(a • eᵢ, b • eⱼ)` to `a * b * M i j`. -/
@[simp]
theorem finsuppBilinForm_single_single (M : Matrix I I R) (i j : I) (a b : R) :
    M.finsuppBilinForm (Finsupp.single i a) (Finsupp.single j b) = a * b * M i j := by
  simp [finsuppBilinForm, mul_comm, mul_left_comm]

/-- A symmetric Gram matrix gives a symmetric form. -/
theorem finsuppBilinForm_isSymm {M : Matrix I I R} (hM : M.IsSymm) :
    LinearMap.BilinForm.IsSymm M.finsuppBilinForm := by
  have hf : LinearMap.flip M.finsuppBilinForm = M.finsuppBilinForm := by
    refine Finsupp.lhom_ext fun i a => Finsupp.lhom_ext fun j b => ?_
    rw [LinearMap.flip_apply, finsuppBilinForm_single_single, finsuppBilinForm_single_single,
      hM.apply i j]
    ring
  exact LinearMap.BilinForm.isSymm_def.2 fun x y => by
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ hf y x

end Matrix
