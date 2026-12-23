import Canon.Lemmas.Links.StateIntegral.Coefficient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The coefficient field of a state integral

The proof of the evaluation of a state integral at a rational point works with the field
`StateIntegral.coefficientField`. It contains the official coefficient field, and it is larger: the
official field has finite degree over the rationals, the field of the proof has all roots of unity.

## Main results

* `Published.Links.CoefficientField.coefficientField_le`: the field of the proof contains
  `Published.StateIntegral.coefficientField`, the field that the coefficients generate.
* `Published.Links.CoefficientField.coefficientField_lt`: it is never equal to it.
-/

namespace Published.Links.CoefficientField

open _root_.StateIntegral

variable {A B M N : ℕ}

/-- **The coefficient field** of a state integral lies in the field with which the proof works. -/
theorem coefficientField_le (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (P Q : ℤ) (h : ℝ) : Published.StateIntegral.coefficientField A B M N P Q h ≤
      _root_.StateIntegral.coefficientField A B M N :=
  Subfield.closure_le.2 <| Set.image_subset_iff.2 fun _ hw => coefficient_mem hB hM hN hMN P Q hw.1

/-- **The two fields differ**: the official field is a finite extension of the rationals, and the
field of the proof contains all roots of unity. -/
theorem coefficientField_lt (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (P Q : ℤ) (h : ℝ) :
    Published.StateIntegral.coefficientField A B M N P Q h <
      _root_.StateIntegral.coefficientField A B M N := by
  have hB := hA.trans hAB
  have hle := coefficientField_le (A := A) hB hM hN hMN P Q h
  refine hle.lt_of_ne fun he => ?_
  have hs : √((M : ℝ) * N) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  let S := Published.StateIntegral.coefficient A B M N P Q '' saddles A B √((M : ℝ) * N) h
  have : Finite S := ((finite_saddles hA hAB hs).image _).to_subtype
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => IsAlgebraic.isIntegral <|
      isAlgebraic_of_mem_coefficientField hA hB hM hN (hle (Subfield.subset_closure hx))
  have hK : Published.StateIntegral.coefficientField A B M N P Q h ≤
      (IntermediateField.adjoin ℚ S).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin ℚ S)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes
    (Module.finrank ℚ (IntermediateField.adjoin ℚ S) + 2)
  have hζ := Complex.isPrimitiveRoot_exp p hprime.ne_zero
  have hmem : _ ∈ IntermediateField.adjoin ℚ S :=
    hK (he ▸ mem_coefficientField_of_pow_eq_one hprime.pos hζ.pow_eq_one)
  have hdeg : (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / p))).natDegree ≤ _ :=
    (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
      (⟨_, hmem⟩ : IntermediateField.adjoin ℚ S))).symm.trans_le (minpoly.natDegree_le _)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hprime.pos, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime hprime] at hdeg
  omega

end Published.Links.CoefficientField
