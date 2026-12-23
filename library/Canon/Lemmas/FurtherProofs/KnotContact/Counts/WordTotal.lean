/-
The number of discs with a given word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordCount

/-!
# Totals of words

The integers in front of a word with all exponents of `λ`, `μ` and `U` add up to the number of discs
with this word, which does not see the Seifert normal and the capping paths.

## Main definitions

* `KnotContact.total`: the sum of the integers of a coefficient.
* `KnotContact.wordTotal w`: the sum of the integers in front of the word `w`.

## Main results

* `KnotContact.wordTotal_eq_wordCount`: words with one class.
-/

noncomputable section

namespace KnotContact

variable {X : Type*}

/-- The sum of the integers of a coefficient. -/
def total : Coefficient →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (Fin 3 →₀ ℤ) 1

private theorem total_single (a : Fin 3 →₀ ℤ) (z : ℤ) :
    total (AddMonoidAlgebra.single a z) = z := by
  simp [total]

/-- The sum of the integers in front of the word `w`, over all exponents of `λ`, `μ` and `U`. -/
def wordTotal (w : List X) : FreeAlgebra Coefficient X →+ ℤ where
  toFun p := total ((FreeAlgebra.basisFreeMonoid Coefficient X).repr p (FreeMonoid.ofList w))
  map_zero' := by simp
  map_add' p q := by simp

/-- The total of one word. -/
theorem wordTotal_single_smul [DecidableEq X] (w w' : List X) (a : Fin 3 →₀ ℤ) (z : ℤ) :
    wordTotal w ((AddMonoidAlgebra.single a z : Coefficient) •
      (w'.map (FreeAlgebra.ι Coefficient)).prod) = if w = w' then z else 0 := by
  have h1 : (w'.map (FreeAlgebra.ι Coefficient)).prod =
      FreeAlgebra.basisFreeMonoid Coefficient X (FreeMonoid.ofList w') := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  rw [wordTotal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply]
  split_ifs with hw
  · subst hw
    rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, total_single]
  · rw [Finsupp.single_eq_of_ne (by simpa using hw), smul_zero, map_zero]

/-- Words with associated coefficients have associated totals. -/
theorem wordTotal_associated {Y : Type*} {w : List X} {v : List Y} {p : FreeAlgebra Coefficient X}
    {q : FreeAlgebra Coefficient Y}
    (h : Associated ((FreeAlgebra.basisFreeMonoid Coefficient X).repr p (FreeMonoid.ofList w))
      ((FreeAlgebra.basisFreeMonoid Coefficient Y).repr q (FreeMonoid.ofList v))) :
    Associated (wordTotal w p) (wordTotal v q) :=
  h.map total

/-- If all discs with a word have one class, then its integer is their number. -/
theorem wordTotal_eq_wordCount {w : List X} {p : FreeAlgebra Coefficient X} {a : Fin 3 → ℤ}
    (h : ∀ b, wordCount w b p ≠ 0 → b = a) : wordTotal w p = wordCount w a p := by
  have h1 : (FreeAlgebra.basisFreeMonoid Coefficient X).repr p (FreeMonoid.ofList w) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) (wordCount w a p) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hb
    · rw [← hb]
      rfl
    · by_contra h2
      refine hb ?_
      rw [← h (Finsupp.equivFunOnFinite b) (by simpa [wordCount] using h2), Equiv.symm_apply_apply]
  rw [wordTotal, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, total_single]

end KnotContact

end
