/-
The divided differences of the staircase monomial, and the linearity of the nilHecke algebra.
-/
import Canon.Published3.NilHecke.PermutationOperator
import Canon.RingTheory.NilHecke.Idempotent
import Canon.RingTheory.NilHecke.Schubert.Leaves

/-!
# The polynomials as a module over the symmetric polynomials

* `Published3.linearIndependent_staircase`, `Published3.span_staircase`: the divided differences
  `∂_{w⁻¹ w₀} x^δ` of the staircase monomial are independent over the symmetric polynomials, and
  they generate all polynomials.
* `Published3.polynomialRep_smul`: the nilHecke algebra acts on polynomials by maps that are linear
  over the symmetric polynomials.
-/

namespace Published3

open Equiv MvPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- The divided differences of the staircase monomial are the Schubert polynomials. -/
theorem staircase_eq : (fun w : Perm (Fin (n + 1)) => permutationDividedDifference R
    (w⁻¹ * Fin.revPerm) (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))) = schubertPolynomial R := by
  rw [← (Schubert.hLongest n).1]
  rfl

/-- The divided differences of the staircase monomial are independent over the symmetric
polynomials. -/
theorem linearIndependent_staircase : LinearIndependent (symmetricSubalgebra (Fin (n + 1)) R)
    fun w : Perm (Fin (n + 1)) => permutationDividedDifference R (w⁻¹ * Fin.revPerm)
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) := by
  rw [staircase_eq]
  exact (Schubert.leaves R n).li

/-- The divided differences of the staircase monomial generate the polynomials over the symmetric
polynomials. -/
theorem span_staircase : ⊤ ≤ Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
    (Set.range fun w : Perm (Fin (n + 1)) => permutationDividedDifference R (w⁻¹ * Fin.revPerm)
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))) := by
  rw [staircase_eq]
  exact (Schubert.leaves R n).sp

variable {n}

/-- An element of the nilHecke algebra acts on polynomials by a map that is linear over the
symmetric polynomials. -/
theorem polynomialRep_smul (a : NilHeckeAlgebra R n) (s : symmetricSubalgebra (Fin (n + 1)) R)
    (P : MvPolynomial (Fin (n + 1)) R) :
    NilHeckeAlgebra.polynomialRep R n a (s • P) = s • NilHeckeAlgebra.polynomialRep R n a P := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (NilHeckeAlgebra.Rel R n) a
  rw [NilHeckeAlgebra.polynomialRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  induction b using FreeAlgebra.induction generalizing P with
  | grade0 r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_comm]
  | grade1 x =>
    rw [nilHeckeAction, FreeAlgebra.lift_ι_apply]
    cases x with
    | inl k => exact mul_smul_comm _ _ _
    | inr j => exact (divDiffSymmLinear R j).map_smul s P
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, smul_add]

end Published3
