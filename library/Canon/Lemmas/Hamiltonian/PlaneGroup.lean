/-
The vector group of the plane and constant groups as complex algebraic groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.CotangentFunctions
import Canon.Lemmas.Hadic.FunctionMonoid
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Pi

/-!
# Two test groups

The vector group `𝔾_a²`, with coordinate ring `ℂ[X] ⊗ ℂ[X]`, which is commutative of dimension
two, and the constant group of a finite group, whose points are its elements.

## Main definitions

* `HamiltonianWitness.vectorPlane`: the group `𝔾_a²`.
* `HamiltonianWitness.constantGroup`: the constant group.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra Polynomial WithConv ComplexAlgebraicGroup

namespace HamiltonianWitness

section VectorPlane

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The vector group `𝔾_a²`. -/
def vectorPlane : ComplexAlgebraicGroup where
  functions := ℂ[X] ⊗[ℂ] ℂ[X]
  finiteType := Algebra.FiniteType.trans (S := ℂ[X]) inferInstance inferInstance

/-- The first coordinate. -/
def firstCoordinate : vectorPlane.functions := (X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X])

/-- The second coordinate. -/
def secondCoordinate : vectorPlane.functions := (1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])

/-- The functions on the vector group are smooth. -/
theorem smooth_vectorPlane : Algebra.Smooth ℂ vectorPlane.functions := by
  have : Algebra.Smooth ℂ ℂ[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp ℂ ℂ[X] (ℂ[X] ⊗[ℂ] ℂ[X])

/-- The first coordinate is primitive. -/
theorem comul_firstCoordinate : comul (R := ℂ) firstCoordinate =
    firstCoordinate ⊗ₜ[ℂ] (1 : vectorPlane.functions) + 1 ⊗ₜ firstCoordinate := by
  change comul (R := ℂ) ((X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X])) =
    ((X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X])) ⊗ₜ[ℂ] (1 : ℂ[X] ⊗[ℂ] ℂ[X]) +
      (1 : ℂ[X] ⊗[ℂ] ℂ[X]) ⊗ₜ[ℂ] ((X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X]))
  simp [TensorProduct.comul_tmul, HopfPoint.AdditiveGroup.comul_X, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, add_tmul]

/-- The second coordinate is primitive. -/
theorem comul_secondCoordinate : comul (R := ℂ) secondCoordinate =
    secondCoordinate ⊗ₜ[ℂ] (1 : vectorPlane.functions) + 1 ⊗ₜ secondCoordinate := by
  change comul (R := ℂ) ((1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) =
    ((1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) ⊗ₜ[ℂ] (1 : ℂ[X] ⊗[ℂ] ℂ[X]) +
      (1 : ℂ[X] ⊗[ℂ] ℂ[X]) ⊗ₜ[ℂ] ((1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X]))
  simp [TensorProduct.comul_tmul, HopfPoint.AdditiveGroup.comul_X, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, tmul_add]

/-- The coordinates generate the functions. -/
theorem adjoin_coordinates :
    Algebra.adjoin ℂ ({firstCoordinate, secondCoordinate} : Set vectorPlane.functions) = ⊤ := by
  let x₁ : ℂ[X] ⊗[ℂ] ℂ[X] := (X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X])
  let x₂ : ℂ[X] ⊗[ℂ] ℂ[X] := (1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])
  suffices h : Algebra.adjoin ℂ ({x₁, x₂} : Set (ℂ[X] ⊗[ℂ] ℂ[X])) = ⊤ from h
  refine top_unique fun u _ ↦ ?_
  induction u using TensorProduct.induction_on with
  | zero => exact Subalgebra.zero_mem _
  | add u v hu hv => exact Subalgebra.add_mem _ (hu trivial) (hv trivial)
  | tmul a b =>
    have ha : a ⊗ₜ[ℂ] (1 : ℂ[X]) = aeval x₁ a :=
      DFunLike.congr_fun (Polynomial.algHom_ext (f := (Algebra.TensorProduct.includeLeft :
        ℂ[X] →ₐ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X])) (g := aeval x₁) (by rw [aeval_X]; rfl)) a
    have hb : (1 : ℂ[X]) ⊗ₜ[ℂ] b = aeval x₂ b :=
      DFunLike.congr_fun (Polynomial.algHom_ext (f := (Algebra.TensorProduct.includeRight :
        ℂ[X] →ₐ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X])) (g := aeval x₂) (by rw [aeval_X]; rfl)) b
    rw [show a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : ℂ[X])) * ((1 : ℂ[X]) ⊗ₜ b) by simp, ha, hb]
    exact Subalgebra.mul_mem _
      (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton ℂ _))
      (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton ℂ _))

/-- The tangent vector along the second coordinate. -/
theorem exists_secondTangent : ∃ η : vectorPlane.LieAlg,
    PointDerivation.toForm ℂ _ η firstCoordinate = 0 ∧
      PointDerivation.toForm ℂ _ η secondCoordinate = 1 := by
  let E : ℂ[X] →ₐ[ℂ] ℂ := aeval 0
  let d : ℂ[X] →ₗ[ℂ] ℂ := E.toLinearMap ∘ₗ derivative
  let F : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map E.toLinearMap d
  let ε : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] ℂ := counit
  have hε : ∀ a : ℂ[X], counit (R := ℂ) a = E a := fun a ↦
    DFunLike.congr_fun (Polynomial.algHom_ext (f := Bialgebra.counitAlgHom ℂ ℂ[X]) (g := E)
      (by simp [E, HopfPoint.AdditiveGroup.counit_X])) a
  have hF : ∀ u w, F (u * w) = ε u * F w + F u * ε w := fun u w ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | tmul a' b' => simp [F, ε, d, hε, derivative_mul]; ring
  refine ⟨PointDerivation.mk (H := vectorPlane.functions) F hF, ?_, ?_⟩
  · change F ((X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X])) = 0
    simp [F, d, E]
  · change F ((1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) = 1
    simp [F, d, E]

/-- A point derivation of the vector group is determined by the coordinates. -/
theorem tangent_plane_ext {ξ η : vectorPlane.LieAlg}
    (h1 : PointDerivation.toForm ℂ _ ξ firstCoordinate = PointDerivation.toForm ℂ _ η firstCoordinate)
    (h2 : PointDerivation.toForm ℂ _ ξ secondCoordinate =
      PointDerivation.toForm ℂ _ η secondCoordinate) : ξ = η :=
  PointDerivation.ext fun a ↦ by
    have ha : a ∈ Algebra.adjoin ℂ ({firstCoordinate, secondCoordinate} : Set vectorPlane.functions) :=
      adjoin_coordinates ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one,
        PointDerivation.toForm_one]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, hx, hy]

/-- The Lie algebra of the vector group is abelian. -/
theorem lie_eq_zero (ξ η : vectorPlane.LieAlg) : ⁅ξ, η⁆ = 0 := by
  apply tangent_plane_ext <;>
  · rw [map_zero, LinearMap.zero_apply, PointDerivation.toForm_lie, LinearMap.convMul_apply,
      LinearMap.convMul_apply]
    simp [comul_firstCoordinate, comul_secondCoordinate, PointDerivation.toForm_one]

/-- The adjoint action of the vector group is trivial. -/
theorem adjoint_eq_self (g : vectorPlane.Point) (ξ : vectorPlane.LieAlg) :
    PointDerivation.adjoint g ξ = ξ := by
  have hi : ∀ c, comul (R := ℂ) c = c ⊗ₜ[ℂ] (1 : vectorPlane.functions) + 1 ⊗ₜ c →
      ∀ h : vectorPlane.Point, rightShift h c = c + h c • 1 ∧ leftShift h c = h c • 1 + c := by
    intro c hc h
    constructor <;>
      simp [rightShift, leftShift, hc]
  apply tangent_plane_ext <;> rw [PointDerivation.adjoint_apply, pointConjugation, AlgHom.comp_apply]
  · rw [(hi _ comul_firstCoordinate _).1, map_add, map_smul, map_one,
      (hi _ comul_firstCoordinate _).2, map_add, map_add, map_smul, map_smul,
      PointDerivation.toForm_one]
    simp
  · rw [(hi _ comul_secondCoordinate _).1, map_add, map_smul, map_one,
      (hi _ comul_secondCoordinate _).2, map_add, map_add, map_smul, map_smul,
      PointDerivation.toForm_one]
    simp

end VectorPlane

section Constant

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The constant group of a finite group. -/
def constantGroup : ComplexAlgebraicGroup where
  functions := Γ → ℂ

/-- The functions on a constant group are smooth. -/
theorem smooth_constantGroup : Algebra.Smooth ℂ (constantGroup Γ).functions :=
  (⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩ :
    Algebra.Smooth ℂ (Γ → ℂ))

variable {Γ}

/-- The point given by an element. -/
def constantPoint (x : Γ) : (constantGroup Γ).Point := Pi.evalAlgHom ℂ (fun _ : Γ ↦ ℂ) x

/-- The points multiply as the elements. -/
theorem constantPoint_mul (x y : Γ) :
    (toConv (constantPoint x) * toConv (constantPoint y)).ofConv = constantPoint (x * y) :=
  AlgHom.ext fun f ↦ (AlgHom.convMul_apply _ _ f).trans
    (Hadic.FunctionMonoid.lift_eval_comul f x y)

/-- The inverse point is that of the inverse element. -/
theorem pointInv_constantPoint (x : Γ) : pointInv (constantPoint x) = constantPoint x⁻¹ :=
  rfl

end Constant

end HamiltonianWitness

end
