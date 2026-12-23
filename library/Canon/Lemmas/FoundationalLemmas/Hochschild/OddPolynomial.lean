import Canon.Lemmas.FoundationalLemmas.Hochschild.DegreeZero
import Canon.Lemmas.FoundationalLemmas.Hochschild.KoszulValues
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# A polynomial ring on an odd generator, and a module that is not flat by equations

In the tensor algebra `ℤ[x]` on a class `x` of degree one the element `x` does not commute with
itself up to sign: the graded commutator of `x` with itself is `2 x²`.  So the class of `x²` in
`HH_{0,2}` has order exactly two.  The integers modulo two are not flat by equations over `ℤ`.

## Main results

* `FoundationalLemmas.HochschildKoszul.two_zsmul_classOf_sq`,
  `FoundationalLemmas.HochschildKoszul.classOf_sq_ne_zero`: the class of `x²` has order two.
* `FoundationalLemmas.HochschildKoszul.not_isFlatByEquations_zmod_two`.
-/

open Algebra Algebra.GradedHochschildHomology MvPolynomial

namespace FoundationalLemmas.HochschildKoszul

/-- The integers modulo two are not flat by equations over the integers. -/
theorem not_isFlatByEquations_zmod_two : ¬ IsFlatByEquations ℤ (ZMod 2) := by
  intro h
  obtain ⟨k, a, y, hy, ha⟩ := h (l := 1) ![2] ![1] (by simp; decide)
  have h1 := hy 0
  have h0 : ∀ j, a 0 j = 0 := fun j => by simpa using ha j
  simp [h0] at h1

/-- The grading of `ℤ[x]` with `x` of degree one. -/
noncomputable abbrev oddLine : ℤ → Submodule ℤ (MvPolynomial Unit ℤ) :=
  weightedHomogeneousSubmodule ℤ (fun _ : Unit => (1 : ℤ))

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The square of `x` has degree two. -/
theorem sq_mem_oddLine : (X () * X () : MvPolynomial Unit ℤ) ∈ oddLine 2 :=
  (isWeightedHomogeneous_X ℤ (fun _ : Unit => (1 : ℤ)) ()).mul
    (isWeightedHomogeneous_X ℤ (fun _ : Unit => (1 : ℤ)) ())

variable [SetLike.GradedSMul (GradedModule.trivialGrading ℤ) oddLine]
  [SetLike.GradedSMul (opGrading oddLine) oddLine]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
    s ∈ GradedModule.trivialGrading ℤ j → r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : MvPolynomial Unit ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
    a ∈ oddLine j → a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : MvPolynomial Unit ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
    m ∈ oddLine j → (r • (1 : MvPolynomial Unit ℤ)) • m =
      Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : MvPolynomial Unit ℤ)) • m))
  (hflat : IsFlatByEquations ℤ (MvPolynomial Unit ℤ))

/-- Twice the class of `x²` is zero: it is the graded commutator of `x` with itself. -/
theorem two_zsmul_classOf_sq :
    (2 : ℤ) • classOf (GradedModule.trivialGrading ℤ) oddLine oddLine hR hA hM hflat 0 2
      ⟨(X () * X () : MvPolynomial Unit ℤ), sq_mem_oddLine⟩ = 0 := by
  rw [← map_zsmul]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  rw [koszulBoundaries_zero]
  refine AddSubgroup.subset_closure ⟨1, 1, rfl, X (), isWeightedHomogeneous_X ℤ _ (),
    X (), isWeightedHomogeneous_X ℤ _ (), ?_⟩
  simp
  exact (two_zsmul _).symm

/-- The class of `x²` is not zero: every graded commutator has an even coefficient of `x²`. -/
theorem classOf_sq_ne_zero :
    classOf (GradedModule.trivialGrading ℤ) oddLine oddLine hR hA hM hflat 0 2
      ⟨(X () * X () : MvPolynomial Unit ℤ), sq_mem_oddLine⟩ ≠ 0 := by
  intro h
  have hb := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  rw [koszulBoundaries_zero] at hb
  replace hb : (X () * X () : MvPolynomial Unit ℤ) ∈ AddSubgroup.closure _ := hb
  generalize hsq : (X () * X () : MvPolynomial Unit ℤ) = y at hb
  have key : (2 : ℤ) ∣ coeff (Finsupp.single () 2) y := by
    clear hsq
    induction hb using AddSubgroup.closure_induction with
    | zero => simp
    | add z w _ _ hz hw => rw [coeff_add]; exact dvd_add hz hw
    | neg z _ hz => rw [coeff_neg]; exact hz.neg_right
    | mem z hz =>
      obtain ⟨i, j, -, m, -, a, -, rfl⟩ := hz
      rw [op_smul_eq_mul, smul_eq_mul, coeff_sub, mul_comm a m, coeff_smul]
      rcases Int.units_eq_one_or (Int.negOnePow (i * j)) with h' | h'
      · simp [h']
      · simp [h']
        omega
  simp [← hsq, ← sq, X_pow_eq_monomial, coeff_monomial] at key

end FoundationalLemmas.HochschildKoszul
