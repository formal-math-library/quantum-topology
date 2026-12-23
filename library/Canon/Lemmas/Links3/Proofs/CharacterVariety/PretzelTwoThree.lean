import Canon.Lemmas.Links3.CharacterVariety.PretzelTwoThree
import Canon.Lemmas.TemperleyLieb.QuantumInteger
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Basic

/-!
# The trace equations of the pretzel knots `(-2, 3, 2 n + 1)`

The proofs write the two trace equations and their eliminant with the values at `y` of the Chebyshev
polynomials `S (n - 1)` and `S (n - 2)` only, and over any ring. At the variables of the ring of
polynomials in the traces they are the official ones. These have integer coefficients, and at the
elements of any ring the equations of the proofs are their values.

## Main results

* `Published3.Links.PretzelTwoThree.surfacePoly_eq`, `relationPoly_eq`, `relationIdeal_eq`: the
  trace equations and their ideal.
* `Published3.Links.PretzelTwoThree.eliminant_eq`: the eliminant is the resultant.
* `Published3.Links.PretzelTwoThree.exists_tracePolys_eq`, `exists_eliminant_eq`: the equations at
  the elements of any ring.
-/

namespace Published3.Links.PretzelTwoThree

open MvPolynomial Polynomial.Chebyshev Published3.PretzelTwoThree

/-- The difference of the traces of the two words of the relation. -/
theorem surfacePoly_eq : Canon.PretzelTwoThree.surfacePoly (X 0) (X 1) (X 2) = traceP := by
  rw [Canon.PretzelTwoThree.surfacePoly, traceP]
  ring

/-- The Chebyshev polynomials at the variable `y` as values in the ring of polynomials. -/
theorem chebyshevY_eq (k : ℤ) :
    chebyshevY k = (S (MvPolynomial (Fin 3) ℂ) k).eval (X 1) :=
  aeval_S _ _

/-- The recursion of the Chebyshev polynomials towards smaller indices. -/
theorem chebyshevY_sub_two (k : ℤ) :
    chebyshevY (k - 2) = X 1 * chebyshevY (k - 1) - chebyshevY k := by
  simp [chebyshevY, S_sub_two]

/-- The difference of the traces of the two sides of the relation. -/
theorem relationPoly_eq (n : ℤ) :
    Canon.PretzelTwoThree.relationPoly n (X 0) (X 1) (X 2) = traceQ n := by
  have h3 := chebyshevY_sub_two (n - 1)
  have h4 := chebyshevY_sub_two (n - 2)
  have h5 := chebyshevY_sub_two (n - 3)
  rw [show n - 1 - 2 = n - 3 by ring, show n - 1 - 1 = n - 2 by ring] at h3
  rw [show n - 2 - 2 = n - 4 by ring, show n - 2 - 1 = n - 3 by ring] at h4
  rw [show n - 3 - 2 = n - 5 by ring, show n - 3 - 1 = n - 4 by ring] at h5
  rw [Canon.PretzelTwoThree.relationPoly, Canon.PretzelTwoThree.relationForm, ← chebyshevY_eq,
    ← chebyshevY_eq, traceQ, h5, h4, h3]
  ring

/-- The ideal of the two trace equations. -/
theorem relationIdeal_eq (n : ℤ) : Canon.PretzelTwoThree.relationIdeal n = relationIdeal n := by
  rw [Canon.PretzelTwoThree.relationIdeal, relationIdeal, surfacePoly_eq, relationPoly_eq]

/-- **The eliminant is the resultant** of the two trace equations. -/
theorem eliminant_eq (n : ℤ) :
    Canon.PretzelTwoThree.eliminant n (X 0) (X 1) = traceResultant n := by
  have h := Canon.PretzelTwoThree.sq_add_sq_sub_eq_one n (X 1 : MvPolynomial (Fin 2) ℂ)
  have hs (k : ℤ) : (S (MvPolynomial (Fin 2) ℂ) k).eval (X 1) = chebyshev k := (aeval_S _ _).symm
  have hr (k : ℤ) : chebyshev (k - 2) = X 1 * chebyshev (k - 1) - chebyshev k := by
    simp [chebyshev, S_sub_two]
  have h3 := hr (n - 1)
  have h4 := hr (n - 2)
  have h5 := hr (n - 3)
  rw [show n - 1 - 2 = n - 3 by ring, show n - 1 - 1 = n - 2 by ring] at h3
  rw [show n - 2 - 2 = n - 4 by ring, show n - 2 - 1 = n - 3 by ring] at h4
  rw [show n - 3 - 2 = n - 5 by ring, show n - 3 - 1 = n - 4 by ring] at h5
  rw [hs, hs] at h
  rw [traceResultant_eq_det n rfl rfl rfl rfl rfl rfl rfl, Canon.PretzelTwoThree.eliminant,
    Canon.PretzelTwoThree.planeModel, Canon.PretzelTwoThree.constantForm,
    Canon.PretzelTwoThree.squareForm, hs, hs, h5, h4, h3]
  generalize chebyshev (n - 1) = p at *
  generalize chebyshev (n - 2) = q at *
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination -(X 1 + 2 - X 0 ^ 2) * q * X 0 ^ 4 * h

section Values

variable (R : Type*) [CommRing R] (n : ℤ)

/-- **The trace equations at the elements of a ring.** The official polynomials have integer
coefficients, and the two trace equations of the proofs are the values of these integer polynomials
at the elements of any commutative ring. -/
theorem exists_tracePolys_eq : ∃ p q : MvPolynomial (Fin 3) ℤ,
    map (Int.castRingHom ℂ) p = traceP ∧ map (Int.castRingHom ℂ) q = traceQ n ∧
      ∀ x y z : R, Canon.PretzelTwoThree.surfacePoly x y z = aeval ![x, y, z] p ∧
        Canon.PretzelTwoThree.relationPoly n x y z = aeval ![x, y, z] q := by
  refine ⟨Canon.PretzelTwoThree.surfacePoly (X 0) (X 1) (X 2),
    Canon.PretzelTwoThree.relationPoly n (X 0) (X 1) (X 2), ?_, ?_, fun x y z => ⟨?_, ?_⟩⟩
  · simp only [Canon.PretzelTwoThree.map_surfacePoly, map_X, surfacePoly_eq]
  · simp only [Canon.PretzelTwoThree.map_relationPoly, map_X, relationPoly_eq]
  · simpa using (Canon.PretzelTwoThree.map_surfacePoly
      (aeval ![x, y, z] : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] R).toRingHom (X 0) (X 1) (X 2)).symm
  · simpa using (Canon.PretzelTwoThree.map_relationPoly
      (aeval ![x, y, z] : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] R).toRingHom n (X 0) (X 1) (X 2)).symm

/-- **The eliminant at the elements of a ring.** The official resultant has integer coefficients,
and the eliminant of the proofs is the value of this integer polynomial at the elements of any
commutative ring. -/
theorem exists_eliminant_eq : ∃ p : MvPolynomial (Fin 2) ℤ,
    map (Int.castRingHom ℂ) p = traceResultant n ∧
      ∀ x y : R, Canon.PretzelTwoThree.eliminant n x y = aeval ![x, y] p := by
  refine ⟨Canon.PretzelTwoThree.eliminant n (X 0) (X 1), ?_, fun x y => ?_⟩
  · simp only [Canon.PretzelTwoThree.map_eliminant, map_X, eliminant_eq]
  · simpa using (Canon.PretzelTwoThree.map_eliminant
      (aeval ![x, y] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom n (X 0) (X 1)).symm

end Values

end Published3.Links.PretzelTwoThree
