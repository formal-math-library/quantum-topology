import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.Lemmas.Lie.HighestWeightCharacter.Symmetry

/-!
# The irreducible quotient of a Verma module

The Verma module `M(λ)` has exactly one irreducible quotient, which is `L(λ)`. Its weight space for
the weight `λ - ρ` is a line.

## Main results

* `LieAlgebra.IsKilling.shiftedSimpleModule_unique`: `L(λ)` is the only irreducible quotient.
* `LieAlgebra.IsKilling.finrank_weightSpace_shiftedSimpleModule`: the highest weight has
  multiplicity one.
-/

noncomputable section

open LieModule Module

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (l : Dual K H)

/-- `L(λ)` is the only irreducible quotient of the Verma module `M(λ)`. -/
theorem shiftedSimpleModule_unique :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (ShiftedSimpleModule H b l) ∧
      ∀ N : Submodule (UniversalEnvelopingAlgebra K L) (ShiftedVermaModule H b l),
        IsSimpleModule (UniversalEnvelopingAlgebra K L) (ShiftedVermaModule H b l ⧸ N) →
          N = vermaRadical H b l := by
  refine ⟨isSimpleModule_shiftedSimpleModule H b l, fun N hN => ?_⟩
  rw [isSimpleModule_iff_isCoatom] at hN
  by_contra h
  exact vermaRadical_ne_top H b l (hN.2 _ (lt_of_le_of_ne (le_sSup hN.1) h))

/-- The weight space of `L(λ)` for the weight `λ - ρ` is a line. -/
theorem finrank_weightSpace_shiftedSimpleModule :
    finrank K (weightSpace H (ShiftedSimpleModule H b l) (l - halfSumPos H b)) = 1 := by
  obtain ⟨μ, rfl⟩ : ∃ μ, l = μ + halfSumPos H b := ⟨l - halfSumPos H b, by simp⟩
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  rw [add_sub_cancel_right, finrank_weightSpace_highest hn hh
    (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m) hg]

end LieAlgebra.IsKilling
