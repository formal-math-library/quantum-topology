/-
The rank of integral Khovanov homology after extending the scalars to a field.
-/
import Canon.Lemmas.Khovanov.RationalCoefficients
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Ranks over a field of characteristic zero

The span of a subgroup after a change of coefficients to a field of characteristic zero has its
rank as dimension.  So integral Khovanov homology, rational Khovanov homology and integral
homology with coefficients in such a field have the same dimensions.

## Main results

* `Submodule.finiteDimensional_baseChange_and_finrank_eq`: the dimension of the span.
* `KhovanovB.finite_homology_int`: integral homology is finitely generated.
* `KhovanovB.finrank_homology_rat`: the rational dimension is the integral rank.
-/

open Module
open scoped TensorProduct

/-- The span over a field of characteristic zero of a finitely generated subgroup is finite
dimensional, of dimension its rank. -/
theorem Submodule.finiteDimensional_baseChange_and_finrank_eq (F : Type*) [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [i : Module ℤ M] (N : Submodule ℤ M) [Module.Finite ℤ N] :
    FiniteDimensional F (N.baseChange F) ∧ finrank F (N.baseChange F) = finrank ℤ N := by
  obtain rfl : i = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hb : Function.Bijective (N.toBaseChange F) := by
    refine ⟨fun x y hxy => ?_, N.toBaseChange_surjective F⟩
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := F) N.subtype
      N.injective_subtype ?_
    have hval : ∀ z, (N.toBaseChange F z : F ⊗[ℤ] M) = LinearMap.lTensor F N.subtype z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a x => simp
      | add a b ha hb => simp [ha, hb]
    rw [← hval, ← hval, hxy]
  refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective _ hb), ?_⟩
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  exact (TensorProduct.isBaseChange ℤ N F).finrank_eq

namespace KhovanovB

variable (D : Diagram.PD) (o : D.Orientation) (i j : ℤ)

/-- Integral Khovanov homology is finitely generated. -/
theorem finite_homology_int : Module.Finite ℤ (homology ℤ D o i j) := by
  unfold homology bracketHomology
  exact Module.Finite.quotient ℤ _

/-- The rational dimension is the integral rank. -/
theorem finrank_homology_rat :
    finrank ℚ (homology ℚ D o i j) = finrank ℤ (homology ℤ D o i j) := by
  obtain ⟨e⟩ := nonempty_rat_tensor_homology_linearEquiv D o i j
  rw [← e.finrank_eq]
  exact (TensorProduct.isBaseChange ℤ _ ℚ).finrank_eq

end KhovanovB
