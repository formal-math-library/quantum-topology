import Canon.Lemmas.Links2.SlTwo.Irreducible
import Canon.Lemmas.Ptolemy.SymPowerDerivative

/-!
# The matrices of the symmetric powers of the standard representation

The proofs write the derivative of the representation `σₙ₊₁` of `SL(2, ℂ)` with three matrices,
`Ptolemy.weightMatrix (n + 1)`, `Ptolemy.raiseMatrix (n + 1)` and `Ptolemy.lowerMatrix (n + 1)`, in
the basis of monomials. Binomial coefficients carry them to the matrices of the standard basis of
`sl(2)` in the official irreducible representation with the highest weight `n`,
`Published2.SlTwo.irreducible n`.

## Main results

* `Published2.Links.SlTwo.weightMatrix_eq`, `raiseMatrix_eq`, `lowerMatrix_eq`
* `Published2.Links.SlTwo.pushLie_eq_irreducible`: the whole representation.
-/

open LieAlgebra.SpecialLinear Ptolemy
open scoped Matrix.Norms.L2Operator

namespace Published2.Links.SlTwo

variable (n : ℕ)

/-- The matrix of any element of `sl(2)` in terms of those of the standard basis. -/
theorem eq_irreducible (A : sl (Fin 2) ℂ) :
    A.1 0 0 • weightMatrix (n + 1) +
        (A.1 0 1 • raiseMatrix (n + 1) + A.1 1 0 • lowerMatrix (n + 1)) =
      SlTwo.binomials ℂ n * SlTwo.irreducible n A * (SlTwo.binomials ℂ n)⁻¹ := by
  refine SlTwo.eq_binomials_mul fun i k => ?_
  have hn (k : Fin (n + 1)) : ((n - k : ℕ) : ℂ) = n - k :=
    Nat.cast_sub (Nat.lt_succ_iff.1 k.2)
  simp only [weightMatrix, raiseMatrix, lowerMatrix, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Nat.add_sub_cancel, hn]
  by_cases hik : i = k
  · subst hik
    simp
    ring
  · split_ifs <;> first | (exfalso; omega) | ring

/-- The diagonal part is the matrix of `h`, the element with the rows `1, 0` and `0, -1`. -/
theorem weightMatrix_eq {h : sl (Fin 2) ℂ} (hh : h.1 = !![1, 0; 0, -1]) :
    weightMatrix (n + 1) =
      SlTwo.binomials ℂ n * SlTwo.irreducible n h * (SlTwo.binomials ℂ n)⁻¹ := by
  simp [← eq_irreducible, hh]

/-- The part above the diagonal is the matrix of `e`, the element with the rows `0, 1` and
`0, 0`. -/
theorem raiseMatrix_eq {e : sl (Fin 2) ℂ} (he : e.1 = !![0, 1; 0, 0]) :
    raiseMatrix (n + 1) =
      SlTwo.binomials ℂ n * SlTwo.irreducible n e * (SlTwo.binomials ℂ n)⁻¹ := by
  simp [← eq_irreducible, he]

/-- The part below the diagonal is the matrix of `f`, the element with the rows `0, 0` and
`1, 0`. -/
theorem lowerMatrix_eq {f : sl (Fin 2) ℂ} (hf : f.1 = !![0, 0; 1, 0]) :
    lowerMatrix (n + 1) =
      SlTwo.binomials ℂ n * SlTwo.irreducible n f * (SlTwo.binomials ℂ n)⁻¹ := by
  simp [← eq_irreducible, hf]

/-- **The derivative of the representation `σₙ₊₁` of the proofs is the official irreducible
representation** of `sl(2)` with the highest weight `n`, in the basis of monomials. -/
theorem pushLie_eq_irreducible (A : sl (Fin 2) ℂ) :
    Gauge.pushLie (symPowerExtension (n + 1)) A.1 =
      SlTwo.binomials ℂ n * SlTwo.irreducible n A * (SlTwo.binomials ℂ n)⁻¹ :=
  (pushLie_symPowerExtension (n + 1) A.2).trans (eq_irreducible n A)

end Published2.Links.SlTwo
