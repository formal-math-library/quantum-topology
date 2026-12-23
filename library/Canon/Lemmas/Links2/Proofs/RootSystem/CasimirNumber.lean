import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Casimir
import Canon.Published2.CasimirNumber

/-!
# The quadratic Casimir number

The value `(μ, μ + 2ρ)` of the Casimir element at an integral weight `μ` that the proofs on the
Drinfeld-Kohno theorem use is the official quadratic Casimir number of `μ`.
-/

open QuantumGroup Matrix

namespace Published2.Links.CasimirNumber

variable {I : Type*} [Fintype I] [hdec : DecidableEq I]

/-- The forms on the integral weights: the one of the proofs is the official one divided by the
greatest common divisor of the symmetrisers. -/
theorem symmetriserGcd_mul_weightForm (C : CartanDatum I) (x y : I → ℤ) :
    C.toOther.symmetriserGcd * C.toOther.weightForm x y =
      CasimirNumber.form C (fun i => (x i : ℚ)) fun i => (y i : ℚ) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.weightForm, CasimirNumber.form, dotProduct]
  obtain rfl : hdec = Classical.decEq I := Subsingleton.elim _ _
  let := Classical.decEq I
  have hD : IsUnit (diagonal fun i => (C.d i : ℚ)).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hx : (fun i => (C.toOther.d i * x i : ℚ)) =
      (fun i => (x i : ℚ)) ᵥ* diagonal fun i => (C.d i : ℚ) :=
    funext fun i => by simp [vecMul_diagonal, mul_comm]
  have hy : (fun i => (C.toOther.d i * y i : ℚ)) =
      (diagonal fun i => (C.d i : ℚ)) *ᵥ fun i => (y i : ℚ) :=
    funext fun i => by simp [mulVec_diagonal]
  rw [Canon.CartanDatum.weightForm, mul_div_cancel₀ _
    (Nat.cast_ne_zero.2 C.toOther.symmetriserGcd_pos.ne'), C.dotMatrix_toOther,
    Matrix.mul_inv_rev, hx, hy, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hD,
    Matrix.mul_one, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

/-- For every Cartan datum with finitely many simple roots and every integral weight `μ` the Casimir
value of the proofs is the official quadratic Casimir number. -/
theorem casimirValue_eq (C : CartanDatum I) (μ : I → ℤ) :
    C.toOther.casimirValue μ = CasimirNumber.casimirNumber C fun i => (μ i : ℚ) := by
  rw [Canon.CartanDatum.casimirValue, symmetriserGcd_mul_weightForm, CasimirNumber.casimirNumber]
  congr 1
  funext i
  simp [CartanDatum.rho]

end Published2.Links.CasimirNumber
