/-
Products of Schur functions in two sets of power sums.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm
import Canon.Lemmas.SkeinStructure.Independence.Pieri
import Canon.Lemmas.SkeinStructure.Macdonald.StableOperator
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Products of Schur functions in two sets of power sums

The polynomials in power sums on the left and on the right have the products of two Schur functions
as a basis.  The first variables and the derivatives by them add a cell to one of the two diagrams
or take one away.

## Main definitions

* `FurtherNotions.AnnulusBasis.schurPair`: the product of two Schur functions, one on either side.
* `FurtherNotions.AnnulusBasis.schurPairBasis`: the basis of these products.

## Main results

* `FurtherNotions.AnnulusBasis.pderiv_schur`: the derivative of a Schur function by `p₁` is the sum over
  the diagrams with one cell less.
* `FurtherNotions.AnnulusBasis.X_mul_schurPair`, `FurtherNotions.AnnulusBasis.pderiv_schurPair`: the first
  variables and their derivatives on the basis.
-/

noncomputable section

open MvPolynomial SymmetricFunction SkeinStructure.Macdonald
open scoped TensorProduct

namespace FurtherNotions.AnnulusBasis

variable {K : Type*} [Field K] [CharZero K]

/-- The expansion of `h₁` is the first variable. -/
theorem powerSumCoords_complete_one : powerSumCoords K (complete K 1) = X 0 := by
  rw [← FurtherTheory.powerSumCoords_powerSum 0, powerSum]
  simp

/-- The product of `p₁` with a Schur function, in power sums. -/
theorem X_mul_schur (μ : YoungDiagram) : X 0 * powerSumCoords K (schur K μ) =
    ∑ ν ∈ μ.upperCovers, powerSumCoords K (schur K ν) := by
  rw [← powerSumCoords_complete_one, ← map_mul, SkeinStructure.complete_one_mul_schur, map_sum]

/-- The derivative of a Schur function by `p₁` removes a cell. -/
theorem pderiv_schur (μ : YoungDiagram) : pderiv 0 (powerSumCoords K (schur K μ)) =
    ∑ ν ∈ μ.lowerCovers, powerSumCoords K (schur K ν) := by
  classical
  have ht : ∀ k : ℕ, 0 < k → (2 : K) ^ k ≠ 1 := fun k hk h => by
    have h' : (2 : ℕ) ^ k = 1 := by exact_mod_cast h
    exact absurd h' (Nat.one_lt_two_pow hk.ne').ne'
  have hone : ∀ A B : YoungDiagram, pairing (2 : K) 2 (powerSumCoords K (schur K A))
      (powerSumCoords K (schur K B)) = if A = B then 1 else 0 := fun A B => by
    rw [pairing_schur, schurPairing_self fun k => ht _ k.succ_pos]
  rw [← sub_eq_zero]
  set h := pderiv 0 (powerSumCoords K (schur K μ)) -
    ∑ ν ∈ μ.lowerCovers, powerSumCoords K (schur K ν) with hh
  have key : ∀ A : YoungDiagram, pairing (2 : K) 2 (powerSumCoords K (schur K A)) h = 0 := by
    intro A
    have e := pairing_mul_X (2 : K) 2 0 (powerSumCoords K (schur K A))
      (powerSumCoords K (schur K μ))
    have hr : partRatio (2 : K) 2 0 = 1 := div_self (sub_ne_zero.2 (ht 1 one_pos).symm)
    rw [hr, Nat.cast_zero, zero_add, one_mul, one_mul, mul_comm, X_mul_schur, map_sum,
      LinearMap.sum_apply] at e
    rw [hh, map_sub, ← e, map_sum]
    simp only [hone, Finset.sum_ite_eq', Finset.sum_ite_eq,
      YoungDiagram.mem_upperCovers_iff_mem_lowerCovers, sub_self]
  have hL : (LinearMap.applyₗ h ∘ₗ pairing (2 : K) 2) ∘ₗ (powerSumCoords K).toLinearMap = 0 :=
    (schurBasis K).ext fun A => by simpa using key A
  refine eq_zero_of_pairing_eq_zero ht ht fun α _ => ?_
  have e := LinearMap.congr_fun hL ((powerSumCoords K).symm (monomial α 1))
  simpa using e

variable (K) in
/-- The product of the Schur function of `μ` in the power sums of the left variables and that of
`ν` in those of the right ones. -/
def schurPair (μ ν : YoungDiagram) : MvPolynomial (ℕ ⊕ ℕ) K :=
  rename Sum.inl (powerSumCoords K (schur K μ)) * rename Sum.inr (powerSumCoords K (schur K ν))

omit [CharZero K] in
/-- The isomorphism of the tensor product multiplies. -/
theorem tensorEquivSum_tmul (f g : MvPolynomial ℕ K) :
    tensorEquivSum K ℕ ℕ K (f ⊗ₜ g) = rename Sum.inl f * rename Sum.inr g := by
  have h₁ : (tensorEquivSum K ℕ ℕ K).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      rename Sum.inl := algHom_ext fun i => by simp
  have h₂ : (tensorEquivSum K ℕ ℕ K).toAlgHom.comp Algebra.TensorProduct.includeRight =
      rename Sum.inr := algHom_ext fun i => by simp
  have e : f ⊗ₜ[K] g = (f ⊗ₜ 1) * (1 ⊗ₜ g) := by simp
  rw [e, map_mul, ← h₁, ← h₂]
  rfl

variable (K) in
/-- The products of two Schur functions form a basis. -/
def schurPairBasis : Module.Basis (YoungDiagram × YoungDiagram) K (MvPolynomial (ℕ ⊕ ℕ) K) :=
  let b := (schurBasis K).map (powerSumCoords K).toLinearEquiv
  (b.tensorProduct b).map (tensorEquivSum K ℕ ℕ K).toLinearEquiv

/-- The members of the basis. -/
theorem schurPairBasis_apply (μ ν : YoungDiagram) :
    schurPairBasis K (μ, ν) = schurPair K μ ν := by
  simp [schurPairBasis, schurPair, Module.Basis.tensorProduct_apply, tensorEquivSum_tmul]

omit [CharZero K] in
/-- A partial derivative by a variable of the other side is zero. -/
theorem pderiv_rename_eq_zero {f : ℕ → ℕ ⊕ ℕ} {i : ℕ ⊕ ℕ} (hi : i ∉ Set.range f)
    (p : MvPolynomial ℕ K) : pderiv i (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => hi ?_
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact ⟨j, hj⟩

/-- The first variables on both sides add a cell. -/
theorem X_mul_schurPair (μ ν : YoungDiagram) :
    X (Sum.inl 0) * schurPair K μ ν = ∑ α ∈ μ.upperCovers, schurPair K α ν ∧
      X (Sum.inr 0) * schurPair K μ ν = ∑ α ∈ ν.upperCovers, schurPair K μ α := by
  simp only [schurPair]
  constructor
  · rw [← mul_assoc, ← rename_X, ← map_mul, X_mul_schur, map_sum, Finset.sum_mul]
  · rw [mul_left_comm, ← rename_X, ← map_mul, X_mul_schur, map_sum, Finset.mul_sum]

/-- The derivatives by the first variables on both sides remove a cell. -/
theorem pderiv_schurPair (μ ν : YoungDiagram) :
    pderiv (Sum.inl 0) (schurPair K μ ν) = ∑ β ∈ μ.lowerCovers, schurPair K β ν ∧
      pderiv (Sum.inr 0) (schurPair K μ ν) = ∑ β ∈ ν.lowerCovers, schurPair K μ β := by
  simp only [schurPair]
  constructor
  · rw [pderiv_mul, pderiv_rename Sum.inl_injective, pderiv_schur,
      pderiv_rename_eq_zero (f := Sum.inr) (by simp), mul_zero, add_zero, map_sum, Finset.sum_mul]
  · rw [pderiv_mul, pderiv_rename Sum.inr_injective, pderiv_schur,
      pderiv_rename_eq_zero (f := Sum.inl) (by simp), zero_mul, zero_add, map_sum, Finset.mul_sum]

end FurtherNotions.AnnulusBasis
