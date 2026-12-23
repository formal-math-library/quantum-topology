import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Algebraic independence of two families of elementary symmetric polynomials

The elementary symmetric polynomials of three variables are algebraically independent over any
commutative ring, by the fundamental theorem of symmetric polynomials. Taking the coefficients in
a polynomial ring in three further variables gives the independence of the six polynomials
`s₁, …, s₆` of the telescoping decomposition of Khovanov and Rozansky: the elementary symmetric
polynomials of `x₁, x₂, x₃` together with those of `x₄, x₅, x₆`.
-/

namespace KhovanovRozansky

open MvPolynomial

/-- The elementary symmetric polynomials of three variables, written out. -/
theorem esymm_fin_three (R : Type*) [CommRing R] :
    (fun i : Fin 3 => esymm (Fin 3) R ((i : ℕ) + 1))
      = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2] := by
  funext i
  fin_cases i
  · show esymm (Fin 3) R 1 = _
    rw [esymm_one, Fin.sum_univ_three]
    rfl
  · show esymm (Fin 3) R 2 = _
    have e : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
        = {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [esymm, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton]
    simp [add_assoc]
  · show esymm (Fin 3) R 3 = _
    have e : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by decide
    rw [esymm, e, Finset.sum_singleton, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [mul_assoc]

/-- The three elementary symmetric polynomials of three variables are algebraically independent
over the ring of coefficients. -/
theorem algebraicIndependent_esymm_three (R : Type*) [CommRing R] :
    AlgebraicIndependent R
      (![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2] :
        Fin 3 → MvPolynomial (Fin 3) R) := by
  rw [← esymm_fin_three, algebraicIndependent_iff_injective_aeval]
  have h := esymmAlgHom_injective (σ := Fin 3) R (n := 3) (by simp)
  have e : (aeval fun i : Fin 3 => esymm (Fin 3) R ((i : ℕ) + 1))
      = (symmetricSubalgebra (Fin 3) R).val.comp (esymmAlgHom (Fin 3) R 3) := by
    ext i
    simp [esymmAlgHom]
  rw [e]
  exact Subtype.val_injective.comp h

/-- The elementary symmetric polynomials of `x₁, x₂, x₃` together with those of `x₄, x₅, x₆` are
algebraically independent over `ℚ` in the polynomial ring `ℚ[x₁, …, x₆]`. -/
theorem algebraicIndependent_esymm_three_three :
    AlgebraicIndependent ℚ
      (![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
        X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5] :
        Fin 6 → MvPolynomial (Fin 6) ℚ) := by
  have hx := algebraicIndependent_esymm_three ℚ
  have hy := algebraicIndependent_esymm_three (MvPolynomial (Fin 3) ℚ)
  have h := hx.sumElim_comp hy
  have hg : Function.Injective
      (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] :
        Fin 6 → Fin 3 ⊕ Fin 3) :=
    Function.LeftInverse.injective (g := Sum.elim (Fin.castAdd 3) (Fin.natAdd 3)) fun i => by
      fin_cases i <;> rfl
  refine AlgebraicIndependent.of_comp
    (aeval (![X 0, X 1, X 2, C (X 0), C (X 1), C (X 2)] :
      Fin 6 → MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℚ))) ?_
  convert h.comp _ hg using 1
  funext i
  fin_cases i <;> simp

end KhovanovRozansky
