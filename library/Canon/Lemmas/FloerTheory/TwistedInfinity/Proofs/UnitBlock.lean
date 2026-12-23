/-
Lemmas only: triangular matrices with units on the diagonal are invertible.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.UnitriangularBlock

/-!
# Triangular matrices with units on the diagonal

A matrix over a commutative ring with units on the diagonal whose other entries follow a strict
order has an invertible determinant, as it differs from a unitriangular one by a diagonal matrix.

## Main results

* `FloerTheory.TwistedInfinity.isUnit_det_of_strictOrder`: the determinant is a unit.
-/

namespace FloerTheory.TwistedInfinity

/-- A matrix with units on the diagonal whose other non-zero entries follow a strict order has an
invertible determinant. -/
theorem isUnit_det_of_strictOrder {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : ∀ i, IsUnit (M i i)) {r : ι → ι → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a)
    (hzero : ∀ a b, a ≠ b → ¬ r b a → M a b = 0) : IsUnit M.det := by
  choose v hv using hM
  refine IsUnit.of_mul_eq_one (Matrix.diagonal fun i => ((v i)⁻¹ : Rˣ).1).det ?_
  rw [← Matrix.det_mul]
  refine TorsionNonvanishing.det_eq_one_of_strictOrder (fun i => ?_) htrans hirr
    fun a b hab hr => ?_
  · rw [Matrix.mul_diagonal, ← hv, Units.mul_inv]
  · rw [Matrix.mul_diagonal, hzero a b hab hr, zero_mul]

end FloerTheory.TwistedInfinity
