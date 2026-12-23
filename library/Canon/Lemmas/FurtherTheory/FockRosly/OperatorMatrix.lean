/-
Two by two matrices of operators on modules.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Matrices of operators

Upper triangular two by two matrices of operators record a twisted Leibniz rule. This file carries
such matrices along linear maps, and makes them act on products.

## Main definitions

* `FurtherTheory.Intertwines θ P P'`: the linear map `θ` carries the matrix `P` to `P'`.
* `FurtherTheory.matrixMap F P`: the matrix of the linear maps `F ∘ P i j`.
* `FurtherTheory.onLeft e`, `FurtherTheory.onRight e`: operators on a factor of a product.
-/

open TensorProduct

noncomputable section

namespace FurtherTheory

variable {R Z Z' Z'' : Type*} [CommRing R] [AddCommGroup Z] [Module R Z] [AddCommGroup Z']
  [Module R Z'] [AddCommGroup Z''] [Module R Z'']

/-- The linear map `θ` carries the operators of the matrix `P` to those of the matrix `P'`. -/
def Intertwines (θ : Z →ₗ[R] Z') (P : Matrix (Fin 2) (Fin 2) (Module.End R Z))
    (P' : Matrix (Fin 2) (Fin 2) (Module.End R Z')) : Prop :=
  ∀ i j, θ ∘ₗ P i j = P' i j ∘ₗ θ

namespace Intertwines

variable {θ : Z →ₗ[R] Z'} {P Q : Matrix (Fin 2) (Fin 2) (Module.End R Z)}
  {P' Q' : Matrix (Fin 2) (Fin 2) (Module.End R Z')}

theorem one : Intertwines θ 1 1 := fun i j => by
  obtain rfl | h := eq_or_ne i j
  · simp [Module.End.one_eq_id]
  · simp [h]

theorem id (P : Matrix (Fin 2) (Fin 2) (Module.End R Z)) : Intertwines LinearMap.id P P :=
  fun _ _ => rfl

theorem mul (h : Intertwines θ P P') (h' : Intertwines θ Q Q') :
    Intertwines θ (P * Q) (P' * Q') := fun i j => by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  ext z
  simp only [Fin.sum_univ_two, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    Module.End.mul_apply]
  have e (k : Fin 2) : θ (P i k (Q k j z)) = P' i k (Q' k j (θ z)) :=
    (LinearMap.congr_fun (h i k) _).trans (congrArg (P' i k) (LinearMap.congr_fun (h' k j) z))
  rw [e, e]

theorem prod {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) (Module.End R Z)}
    {M' : α → Matrix (Fin 2) (Fin 2) (Module.End R Z')} (h : ∀ a, Intertwines θ (M a) (M' a))
    (A : List α) : Intertwines θ (A.map M).prod (A.map M').prod := by
  induction A with
  | nil => exact one
  | cons a A ih => exact (h a).mul ih

theorem comp {θ' : Z' →ₗ[R] Z''} {P'' : Matrix (Fin 2) (Fin 2) (Module.End R Z'')}
    (h' : Intertwines θ' P' P'') (h : Intertwines θ P P') : Intertwines (θ' ∘ₗ θ) P P'' :=
  fun i j => by
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]

/-- An operator that carries one matrix to another does so as a scalar matrix. -/
theorem iff_scalar_mul {k : Module.End R Z} :
    Intertwines k P Q ↔ Matrix.scalar (Fin 2) k * P = Q * Matrix.scalar (Fin 2) k := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rfl

theorem map {k : Module.End R Z} (h : Intertwines k P Q)
    (l : Module.End R Z →ₐ[R] Module.End R Z') :
    Intertwines (l k) (l.mapMatrix P) (l.mapMatrix Q) := fun i j =>
  (map_mul l k (P i j)).symm.trans ((congrArg l (h i j)).trans (map_mul l (Q i j) k))

end Intertwines

section MatrixMap

variable {A : Type*} [Ring A] [Algebra R A]

/-- The matrix of the linear maps `F ∘ P i j`, for a linear map `F` to an algebra and a matrix `P`
of operators. -/
def matrixMap (F : Z →ₗ[R] A) (P : Matrix (Fin 2) (Fin 2) (Module.End R Z)) :
    Z →ₗ[R] Matrix (Fin 2) (Fin 2) A where
  toFun z := Matrix.of fun i j => F (P i j z)
  map_add' _ _ := Matrix.ext fun _ _ => by simp
  map_smul' _ _ := Matrix.ext fun _ _ => by simp

theorem matrixMap_apply (F : Z →ₗ[R] A) (P : Matrix (Fin 2) (Fin 2) (Module.End R Z)) (z : Z)
    (i j : Fin 2) : matrixMap F P z i j = F (P i j z) :=
  rfl

theorem matrixMap_one (F : Z →ₗ[R] A) (z : Z) : matrixMap F 1 z = Matrix.scalar (Fin 2) (F z) :=
  Matrix.ext fun i j => by
    obtain rfl | h := eq_or_ne i j
    · simp [matrixMap_apply]
    · simp [matrixMap_apply, h]

/-- A linear map that carries `P` to `P'` carries one matrix of linear maps to the other. -/
theorem matrixMap_comp {θ : Z →ₗ[R] Z'} {P : Matrix (Fin 2) (Fin 2) (Module.End R Z)}
    {P' : Matrix (Fin 2) (Fin 2) (Module.End R Z')} (h : Intertwines θ P P') (F : Z' →ₗ[R] A)
    (z : Z) : matrixMap F P' (θ z) = matrixMap (F ∘ₗ θ) P z :=
  Matrix.ext fun i j => congrArg F (LinearMap.congr_fun (h i j) z).symm

/-- Linear maps from a tensor product that agree on pure tensors have the same matrices. -/
theorem matrixMap_congr {F F' : Z ⊗[R] Z' →ₗ[R] A}
    (h : ∀ z z', F (z ⊗ₜ[R] z') = F' (z ⊗ₜ[R] z'))
    (P : Matrix (Fin 2) (Fin 2) (Module.End R (Z ⊗[R] Z'))) (z : Z ⊗[R] Z') :
    matrixMap F P z = matrixMap F' P z := by
  rw [TensorProduct.ext' h]

/-- Linear maps from a product of two tensor products that agree on pure tensors have the same
matrices. -/
theorem matrixMap_congr' {Y Y' : Type*} [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y']
    {F F' : (Z ⊗[R] Y) ⊗[R] (Z' ⊗[R] Y') →ₗ[R] A}
    (h : ∀ z y z' y', F ((z ⊗ₜ[R] y) ⊗ₜ[R] (z' ⊗ₜ[R] y')) = F' ((z ⊗ₜ[R] y) ⊗ₜ[R] (z' ⊗ₜ[R] y')))
    (P : Matrix (Fin 2) (Fin 2) (Module.End R ((Z ⊗[R] Y) ⊗[R] (Z' ⊗[R] Y'))))
    (z : (Z ⊗[R] Y) ⊗[R] (Z' ⊗[R] Y')) : matrixMap F P z = matrixMap F' P z := by
  rw [TensorProduct.ext_fourfold' h]

/-- The product of two matrices of linear maps is that of the operators on the product, also after
a map of algebras. -/
theorem matrixMap_mul {A' : Type*} [Ring A'] [Algebra R A'] (m : A' →ₐ[R] A) (F : Z →ₗ[R] A')
    (F' : Z' →ₗ[R] A') (P : Matrix (Fin 2) (Fin 2) (Module.End R Z))
    (P' : Matrix (Fin 2) (Fin 2) (Module.End R Z')) (z : Z) (z' : Z') :
    matrixMap (m.toLinearMap ∘ₗ F) P z * matrixMap (m.toLinearMap ∘ₗ F') P' z' =
      matrixMap (m.toLinearMap ∘ₗ TensorProduct.lift ((LinearMap.mul R A').compl₁₂ F F'))
        ((Module.End.rTensorAlgHom R Z Z').mapMatrix P *
          (Module.End.lTensorAlgHom R Z' Z).mapMatrix P') (z ⊗ₜ[R] z') :=
  Matrix.ext fun i j => by
    rw [Matrix.mul_apply, matrixMap_apply, Matrix.mul_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_mul m _ _).symm

end MatrixMap

section Factors

variable {T P Q : Type*} [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- The operators on the first factor of a product, as operators on a module equivalent to it. -/
def onLeft (e : T ≃ₗ[R] P ⊗[R] Q) : Module.End R P →ₐ[R] Module.End R T :=
  (e.symm.conjAlgEquiv R).toAlgHom.comp (Module.End.rTensorAlgHom R P Q)

/-- The operators on the second factor of a product, as operators on a module equivalent to it. -/
def onRight (e : T ≃ₗ[R] P ⊗[R] Q) : Module.End R Q →ₐ[R] Module.End R T :=
  (e.symm.conjAlgEquiv R).toAlgHom.comp (Module.End.lTensorAlgHom R Q P)

/-- Operators on different factors commute. -/
theorem commute_onLeft_onRight (e : T ≃ₗ[R] P ⊗[R] Q) (p : Module.End R P) (q : Module.End R Q) :
    Commute (onLeft e p) (onRight e q) := by
  have : Commute (Module.End.rTensorAlgHom R P Q p) (Module.End.lTensorAlgHom R Q P q) :=
    TensorProduct.ext' fun _ _ => rfl
  exact this.map (e.symm.conjAlgEquiv R)

theorem commute_scalar_onLeft (e : T ≃ₗ[R] P ⊗[R] Q) (p : Module.End R P)
    {A : Matrix (Fin 2) (Fin 2) (Module.End R T)} (q : Matrix (Fin 2) (Fin 2) (Module.End R Q))
    (h : ∀ i j, onRight e (q i j) = A i j) : Commute (Matrix.scalar (Fin 2) (onLeft e p)) A :=
  Intertwines.iff_scalar_mul.1 fun i j => h i j ▸ commute_onLeft_onRight e p (q i j)

theorem commute_scalar_onRight (e : T ≃ₗ[R] P ⊗[R] Q) (q : Module.End R Q)
    {A : Matrix (Fin 2) (Fin 2) (Module.End R T)} (p : Matrix (Fin 2) (Fin 2) (Module.End R P))
    (h : ∀ i j, onLeft e (p i j) = A i j) : Commute (Matrix.scalar (Fin 2) (onRight e q)) A :=
  Intertwines.iff_scalar_mul.1 fun i j => h i j ▸ (commute_onLeft_onRight e (p i j) q).symm

end Factors

end FurtherTheory
