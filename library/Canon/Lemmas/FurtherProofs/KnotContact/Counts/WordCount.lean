/-
The integers in front of the words of an element of the algebra of a conormal torus.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Counts of words

An element of the algebra of a conormal torus is a combination of words in the chords and monomials
in `λ`, `μ` and `U`, with integers in front of them.  These integers determine the element.

## Main definitions

* `KnotContact.wordCount w a`: the integer in front of a word and a monomial in `λ`, `μ` and `U`.
-/

noncomputable section

namespace KnotContact

variable {X : Type*}

/-- The integer in front of the word `w` and the exponents `a` of `λ`, `μ` and `U`. -/
def wordCount (w : List X) (a : Fin 3 → ℤ) : FreeAlgebra Coefficient X →+ ℤ where
  toFun p := ((FreeAlgebra.basisFreeMonoid Coefficient X).repr p (FreeMonoid.ofList w)).coeff
    (Finsupp.equivFunOnFinite.symm a)
  map_zero' := by simp
  map_add' p q := by simp

private theorem basis_eq_prod (w : List X) :
    FreeAlgebra.basisFreeMonoid Coefficient X (FreeMonoid.ofList w) =
      (w.map (FreeAlgebra.ι Coefficient)).prod := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]

/-- The integers of one word. -/
theorem wordCount_single_smul [DecidableEq X] (w w' : List X) (a a' : Fin 3 → ℤ) (z : ℤ) :
    wordCount w a ((AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a') z : Coefficient) •
      (w'.map (FreeAlgebra.ι Coefficient)).prod) = if w = w' ∧ a = a' then z else 0 := by
  classical
  have h : (FreeMonoid.ofList w' = FreeMonoid.ofList w) = (w' = w) := by simp
  rw [← basis_eq_prod, wordCount, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp only [h, eq_comm (a := w)]
  by_cases hw : w' = w
  · simp [hw, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm (a := a)]
  · simp [hw]

/-- Elements with the same integers are equal. -/
theorem ext_wordCount {p q : FreeAlgebra Coefficient X}
    (h : ∀ w a, wordCount w a p = wordCount w a q) : p = q := by
  refine (FreeAlgebra.basisFreeMonoid Coefficient X).repr.injective (Finsupp.ext fun w => ?_)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  simpa [wordCount] using h (FreeMonoid.toList w) a

/-- An element is a combination of its words. -/
theorem mem_of_wordCount {S : AddSubgroup (FreeAlgebra Coefficient X)}
    {p : FreeAlgebra Coefficient X} (h : ∀ w a, wordCount w a p ≠ 0 →
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) 1 : Coefficient) •
        (w.map (FreeAlgebra.ι Coefficient)).prod ∈ S) : p ∈ S := by
  let b := FreeAlgebra.basisFreeMonoid Coefficient X
  rw [← b.linearCombination_repr p, Finsupp.linearCombination_apply]
  refine sum_mem fun w _ => ?_
  beta_reduce
  rw [← AddMonoidAlgebra.sum_coeff_single (b.repr p w), Finsupp.sum, Finset.sum_smul]
  refine sum_mem fun a ha => ?_
  have h1 := S.zsmul_mem (h (FreeMonoid.toList w) (Finsupp.equivFunOnFinite a)
    (by simpa [wordCount] using ha)) ((b.repr p w).coeff a)
  rwa [← Int.cast_smul_eq_zsmul Coefficient, smul_smul, ← zsmul_eq_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, ← basis_eq_prod, FreeMonoid.ofList_toList,
    Equiv.symm_apply_apply] at h1

end KnotContact

end
