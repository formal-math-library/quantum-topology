import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZAssociator.Solutions
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Word coefficients of products in `ℂ⟪A, B⟫`

The coefficients `KZ.wordCoeff` of the series `0`, of a variable times a series, and of
`(c A + d B) S`: the coefficient of a word `u v`, with first letter `u`, in `(c A + d B) S` is
the coefficient of `v` in `S` times `c` if `u` is `A` and times `d` if `u` is `B`. The constant
term of such a product is zero.
-/

namespace KZ

open KZAssociator

/-- The coefficients of the series zero are zero. -/
theorem wordCoeff_zero (w : FreeMonoid (Fin 2)) :
    wordCoeff w (0 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) = 0 := by
  simp only [wordCoeff, map_zero, Finsupp.zero_apply]

/-- The coefficient of the word `i v`, with first letter `i`, in the product of the variable
of index `j` with a series `S`: the coefficient of `v` in `S` if `i = j`, and zero otherwise. -/
theorem wordCoeff_of_mul_gen_mul (i j : Fin 2) (v : FreeMonoid (Fin 2))
    (S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff (FreeMonoid.of i * v) (gen j * S) = if i = j then wordCoeff v S else 0 := by
  have hl : (FreeMonoid.of i * v).length = v.length + 1 := by
    rw [FreeMonoid.length_mul, FreeMonoid.length_of, add_comm]
  have hj : (FreeAlgebra.ι ℂ j : FreeAlgebra ℂ (Fin 2)) =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of j) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  have hmem : (FreeAlgebra.ι ℂ j : FreeAlgebra ℂ (Fin 2)) ∈ FreeAlgebra.gradedPart ℂ (Fin 2) 1 := by
    rw [FreeAlgebra.gradedPart, pow_one]
    exact Submodule.subset_span ⟨j, rfl⟩
  have htake : FreeMonoid.ofList ((FreeMonoid.toList (FreeMonoid.of i * v)).take 1) =
      FreeMonoid.of i := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of]
    rfl
  have hdrop : FreeMonoid.ofList ((FreeMonoid.toList (FreeMonoid.of i * v)).drop 1) = v := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of]
    rfl
  classical
  rw [wordCoeff, hl, gen, component_ofHomogeneous_one_mul]
  change (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (FreeAlgebra.ι ℂ j *
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) v.length S)
      (FreeMonoid.of i * v) = _
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart hmem, htake, hdrop, hj,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · rw [if_pos (by rw [hij]), if_pos hij, one_mul]
    rfl
  · rw [if_neg (fun e => hij (FreeMonoid.of_injective e).symm), if_neg hij, zero_mul]

/-- The coefficient of the word `i v`, with first letter `i`, in `(c A + d B) S`: the
coefficient of `v` in `S` times `c` if the first letter is `A`, times `d` if it is `B`. -/
theorem wordCoeff_of_mul_smul_gen_add_mul (c d : ℂ) (i : Fin 2) (v : FreeMonoid (Fin 2))
    (S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff (FreeMonoid.of i * v) ((c • gen 0 + d • gen 1) * S) =
      (if i = 0 then c else d) * wordCoeff v S := by
  have hadd : ∀ x y : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
      wordCoeff (FreeMonoid.of i * v) (x + y) =
        wordCoeff (FreeMonoid.of i * v) x + wordCoeff (FreeMonoid.of i * v) y := fun x y => by
    simp only [wordCoeff, map_add, Finsupp.add_apply]
  have hsmul : ∀ (r : ℂ) (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))),
      wordCoeff (FreeMonoid.of i * v) (r • x) = r * wordCoeff (FreeMonoid.of i * v) x :=
    fun r x => by
      simp only [wordCoeff, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, hadd, hsmul, hsmul, wordCoeff_of_mul_gen_mul,
    wordCoeff_of_mul_gen_mul]
  fin_cases i <;> simp

/-- The constant term of `(c A + d B) S` is zero. -/
theorem wordCoeff_one_smul_gen_add_mul (c d : ℂ)
    (S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff 1 ((c • gen 0 + d • gen 1) * S) = 0 := by
  have h0 : ∀ j : Fin 2, GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0
      (gen j) = 0 := fun j => by
    rw [gen, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]
  rw [wordCoeff, FreeMonoid.length_one, GradedCompletion.component_zero_mul, map_add, map_smul,
    map_smul, h0, h0, smul_zero, smul_zero, add_zero, zero_mul, map_zero, Finsupp.zero_apply]

end KZ
