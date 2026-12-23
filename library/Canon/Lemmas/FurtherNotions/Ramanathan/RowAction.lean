/-
The matrices of the points and of the tangent vectors of a group.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie

/-!
# The action on rows

A matrix `c` of coefficients of a group over a field gives a matrix for every linear form on the
functions, and products of forms go to products of matrices.  If the coefficients generate the
functions, a point derivation is known by its matrix, over every larger field.

## Main definition

* `HopfAlgebra.formMatrix`: the matrix of a linear form.

## Main results

* `HopfAlgebra.formMatrix_mul`: products.
* `HopfAlgebra.eq_of_formMatrix_eq`: point derivations with the same matrix.
-/

noncomputable section

open CurveTorsor WithConv
open scoped TensorProduct

namespace HopfAlgebra

section Field

variable {F A : Type*} [Field F] [CommRing A] [HopfAlgebra F A] {n : ℕ} (c : Fin n → Fin n → A)

/-- The matrix of a linear form. -/
def formMatrix (φ : WithConv (A →ₗ[F] F)) : Matrix (Fin n) (Fin n) F :=
  .of fun i j ↦ φ.ofConv (c i j)

variable {c}

/-- The matrix of a product is the product of the matrices. -/
theorem formMatrix_mul (hc : FDComod.IsComatrix (k := F) c) (φ ψ : WithConv (A →ₗ[F] F)) :
    formMatrix c (φ * ψ) = formMatrix c φ * formMatrix c ψ := by
  ext i j
  simp [formMatrix, Matrix.mul_apply, LinearMap.convMul_apply, hc.1]

/-- The matrix of the counit. -/
theorem formMatrix_one (hc : FDComod.IsComatrix (k := F) c) :
    formMatrix c (1 : WithConv (A →ₗ[F] F)) = 1 := by
  ext i j
  simp [formMatrix, Matrix.one_apply, hc.2]

end Field

variable {k H F : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F] {n : ℕ}
  {c : Fin n → Fin n → H}

variable (F) in
/-- A matrix of coefficients over a larger field. -/
theorem isComatrix_tmul (hc : FDComod.IsComatrix (k := k) c) :
    FDComod.IsComatrix (k := F) fun i j ↦ (1 : F) ⊗ₜ[k] c i j := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [hc.1, TensorProduct.tmul_sum]
  · simp [hc.2]

/-- **Point derivations with the same matrix** are equal if the coefficients generate the functions
on the group. -/
theorem eq_of_formMatrix_eq
    (hgen : Algebra.adjoin k (Set.range fun i : Fin n × Fin n ↦ c i.1 i.2) = ⊤)
    {x y : PointDerivation F (F ⊗[k] H)}
    (h : formMatrix (fun i j ↦ (1 : F) ⊗ₜ[k] c i j) (toConv (PointDerivation.toForm F _ x)) =
      formMatrix (fun i j ↦ (1 : F) ⊗ₜ[k] c i j) (toConv (PointDerivation.toForm F _ y))) :
    x = y := by
  refine lie_ext fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin k (Set.range fun i : Fin n × Fin n ↦ c i.1 i.2) :=
    hgen ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact congrFun (congrFun h i.1) i.2
  | algebraMap r =>
    have h1 : (1 : F) ⊗ₜ[k] algebraMap k H r = algebraMap k F r • (1 : F ⊗[k] H) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, algebraMap_smul]
      rfl
    rw [h1, map_smul, map_smul, PointDerivation.toForm_one, PointDerivation.toForm_one]
  | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb =>
    have h1 : (1 : F) ⊗ₜ[k] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by simp
    rw [h1, PointDerivation.toForm_mul, PointDerivation.toForm_mul, ha, hb]

end HopfAlgebra
