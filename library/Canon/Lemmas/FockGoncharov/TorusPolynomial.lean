/-
Polynomials as rational functions on a split torus.
-/
import Canon.FockGoncharov.HigherTeichmuller.PositiveTransition
import Canon.Lemmas.AlgebraicGeometry.TorusPositive
import Canon.Lemmas.FockGoncharov.LaurentPolynomial

/-!
# Polynomials on a split torus

An integer polynomial in the coordinates is determined by its rational function on the torus, and
a non-zero polynomial with natural coefficients gives a positive one.

## Main statements

* `FockGoncharov.torusPolynomial_injective`: polynomials are determined by their functions.
* `FockGoncharov.isPositive_natPolynomial`: sums of monomials are positive.
-/

open AlgebraicGeometry MvPolynomial

noncomputable section

namespace FockGoncharov

variable {I : Type}

/-- The rational function of a polynomial with natural coefficients. -/
def natPolynomial (I : Type) :
    MvPolynomial I ℕ →+* (torusOfLattice (I →₀ ℤ)).X.left.functionField :=
  (torusPolynomial I).comp (MvPolynomial.map (Nat.castRingHom ℤ))

/-- A variable goes to its coordinate character. -/
theorem torusPolynomial_X (i : I) : torusPolynomial I (X i) =
    torusOfLattice.toFunctionField _ (AddMonoidAlgebra.single (Finsupp.single i 1) 1) := by
  rw [torusPolynomial, eval₂Hom_X']

/-- An integer polynomial is determined by its rational function on the torus. -/
theorem torusPolynomial_injective : Function.Injective (torusPolynomial I) :=
  injective_eval₂Hom (torusOfLattice.toFunctionField_injective (I →₀ ℤ))

/-- A non-zero polynomial with natural coefficients gives a positive rational function. -/
theorem isPositive_natPolynomial {p : MvPolynomial I ℕ} (hp : p ≠ 0) :
    torusOfLattice.IsPositive (natPolynomial I p) := by
  have key : ∀ p : MvPolynomial I ℕ, p = 0 ∨ torusOfLattice.IsPositive (natPolynomial I p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n =>
      induction n with
      | zero => exact Or.inl C_0
      | succ n ih =>
        have h1 : torusOfLattice.IsPositive (natPolynomial I 1) := by
          have := torusOfLattice.IsPositive.character (Λ := I →₀ ℤ) 0
          rwa [← AddMonoidAlgebra.one_def, map_one, ← map_one (natPolynomial I)] at this
        right
        rw [map_add, C_1, map_add]
        rcases ih with h | h
        · rw [h, map_zero, zero_add]; exact h1
        · exact h.add h1
    | add p q hp hq =>
      rcases hp with rfl | hp
      · rwa [zero_add]
      rcases hq with rfl | hq
      · rw [add_zero]; exact Or.inr hp
      · exact Or.inr (by rw [map_add]; exact hp.add hq)
    | mul_X p i hp =>
      rcases hp with rfl | hp
      · exact Or.inl (zero_mul _)
      · right
        have hX : natPolynomial I (X i) =
            torusOfLattice.toFunctionField _ (AddMonoidAlgebra.single (Finsupp.single i 1) 1) := by
          rw [natPolynomial, RingHom.comp_apply, map_X, torusPolynomial_X]
        rw [map_mul, hX]
        exact hp.mul (.character _)
  exact (key p).resolve_left hp

end FockGoncharov
