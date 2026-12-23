/-
The brackets of matrix coefficients of the dual Poisson group that an r-matrix gives.
-/
import Canon.QuantumGroup.DualPoissonGroup

/-!
# The r-matrix formula for the bracket of two coefficients

An element `r` of `𝔤 ⊗ 𝔤` gives a value for the Poisson bracket of two matrix coefficients of the
dual group `G*`: at a point `(g, h)` the bracket of the coefficients of `h` with those of `g` is
`[r, h₁ g₂]`, and the brackets of the coefficients of one factor are `[r, g₁ g₂]` and `[r, h₁ h₂]`.

* `CartanMatrix.standardBracketValue`: the value.
* `CartanMatrix.HasStandardValues`: a Poisson structure with these values for some `r` with a part in
  `𝔫₋ ⊗ 𝔫₊` and a symmetric part in `𝔥 ⊗ 𝔥`.
-/

noncomputable section

open TensorProduct

namespace CartanMatrix

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The two-form `(a, b) ↦ φ [a, g x] ψ [b, h y] - φ (g [a, x]) ψ (h [b, y])`: the difference of
the derivatives of two coefficients along the right and left invariant fields. -/
def invariantFieldPairing (g h : Module.End ℂ (Matrix.ToLieAlgebra ℂ A))
    (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (x y : Matrix.ToLieAlgebra ℂ A) :
    Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ :=
  letI := LieRing.ofAssociativeRing (A := Module.End ℂ (Matrix.ToLieAlgebra ℂ A))
  let ad := (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ A)).toLinearMap
  (LinearMap.mul ℂ ℂ).compl₁₂ (φ ∘ₗ ad.flip (g x)) (ψ ∘ₗ ad.flip (h y)) -
    (LinearMap.mul ℂ ℂ).compl₁₂ (φ ∘ₗ g ∘ₗ ad.flip x) (ψ ∘ₗ h ∘ₗ ad.flip y)

/-- The value of the standard bracket of the coefficients `(s, φ, x)` and `(s', ψ, y)`: the
difference of the right and left invariant bivectors of `r`, where for a coefficient of the
first factor against one of the second the tensor is `-r₂₁`. -/
def standardBracketValue (r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A)
    (s : Fin 2) (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (x : Matrix.ToLieAlgebra ℂ A)
    (s' : Fin 2) (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (y : Matrix.ToLieAlgebra ℂ A) :
    dualGroup A → ℂ :=
  fun p => TensorProduct.lift
    (invariantFieldPairing A (dualGroupComponent A p s) (dualGroupComponent A p s') φ ψ x y)
    (if s = 0 ∧ s' = 1 then -TensorProduct.comm ℂ _ _ r else r)

/-- `P` has on the coefficients the values of the formula for an r-matrix with a part in `𝔫₋ ⊗ 𝔫₊`
and a symmetric part in `𝔥 ⊗ 𝔥`. -/
def HasStandardValues (P : PoissonAlgebra ℂ (dualGroupFunctions A)) : Prop :=
  ∃ r, IsStandardRMatrix A (TensorProduct.comm ℂ _ _ r) ∧ ∀ s φ x s' ψ y,
    (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩ ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ :
      dualGroup A → ℂ) = standardBracketValue A r s φ x s' ψ y

end CartanMatrix
