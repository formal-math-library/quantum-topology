/-
The adjoint action of a flat `SU(2)`-connection with diagonal holonomy on the non-Cartan part
of `sl(2, ℂ)`: formulas.
-/
import Canon.Gauge.AdjointNonCartan
import Canon.Lemmas.Gauge.TorusSU2

/-!
# The non-Cartan part of the adjoint representation in formulas

Conjugation by the diagonal element `diag(a, b)` of `SU(2)` multiplies the matrix units
`E = e₀₁` and `F = e₁₀` by `a²` and `b²`.

## Main results

* `Gauge.adjointNonCartan_apply`: the non-Cartan part of the adjoint representation sends the
  class `γ` to `diag(a², b²)` when the holonomy around `γ` is `diag(a, b)`.
* `Gauge.adjointNonCartan_apply_of_eq_diagonal_exp`: a class of holonomy `diag(e^z, e^{-z})` acts
  through the characters `e^{2z}` and `e^{-2z}`.
* `Gauge.conj_eq_sum_adjointNonCartan`: it is the matrix of the conjugation on the matrices with
  zero diagonal.
-/

namespace Gauge

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
  (σ : FundamentalGroup X x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
  (hσ : ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) ℂ).IsDiag)

/-- The entries of the non-Cartan part of the adjoint representation: the coefficients of
`E = e₀₁` and `F = e₁₀` in the conjugates of `E` and `F`. -/
theorem adjointNonCartan_apply_apply (γ : FundamentalGroup X x₀) (i j : Fin 2) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) i j =
      nonCartanCoord ((σ γ : Matrix (Fin 2) (Fin 2) ℂ) * nonCartanBasis j *
        ((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ)) i :=
  rfl

/-- The non-Cartan part of the adjoint representation in formulas: when the holonomy around
`γ` is `diag(a, b)`, the matrix units `E` and `F` are multiplied by `a²` and `b²`. -/
theorem adjointNonCartan_apply (γ : FundamentalGroup X x₀) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(σ γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2,
        (σ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ 2] := by
  ext i j
  rw [adjointNonCartan_apply_apply, coe_inv_of_isDiag (σ γ) (hσ γ)]
  conv_lhs => rw [coe_eq_diagonal_of_isDiag (σ γ) (hσ γ)]
  fin_cases i <;> fin_cases j <;>
    simp [nonCartanCoord, nonCartanBasis, Matrix.mul_apply, Matrix.diagonal_apply, sq]

/-- The non-Cartan part of the adjoint representation at a class whose holonomy is
`diag(a, b)`. -/
theorem adjointNonCartan_apply_of_eq_diagonal (γ : FundamentalGroup X x₀) (a b : ℂ)
    (hγ : (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![a, b]) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![a ^ 2, b ^ 2] := by
  rw [adjointNonCartan_apply, hγ]
  simp

/-- The non-Cartan part of the adjoint representation at a class whose holonomy is
`diag(e^z, e^{-z})`: the class acts through the characters `e^{2z}` and `e^{-2z}`. -/
theorem adjointNonCartan_apply_of_eq_diagonal_exp (γ : FundamentalGroup X x₀) (z : ℂ)
    (hγ : (σ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp z, Complex.exp (-z)]) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * z), Complex.exp (-(2 * z))] := by
  have e1 : ((2 : ℕ) : ℂ) * z = 2 * z := by push_cast; ring
  have e2 : ((2 : ℕ) : ℂ) * -z = -(2 * z) := by push_cast; ring
  rw [adjointNonCartan_apply_of_eq_diagonal σ hσ γ _ _ hγ, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, e1, e2]

/-- The non-Cartan part of the adjoint representation is the matrix of the adjoint action on
the matrices with zero diagonal: the conjugate of such a matrix `A` by the holonomy around `γ`
is the combination of `E` and `F` whose coefficients are the matrix applied to the coefficients
of `A`. -/
theorem conj_eq_sum_adjointNonCartan (γ : FundamentalGroup X x₀)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i, A i i = 0) :
    (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * A *
        ((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      ∑ i, ((adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ).mulVec (nonCartanCoord A)) i •
        nonCartanBasis i := by
  have h0 := hA 0
  have h1 := hA 1
  rw [adjointNonCartan_apply, coe_inv_of_isDiag (σ γ) (hσ γ)]
  conv_lhs => rw [coe_eq_diagonal_of_isDiag (σ γ) (hσ γ)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonCartanCoord, nonCartanBasis, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.mulVec, dotProduct, sq, h0, h1] <;> ring

end Gauge
