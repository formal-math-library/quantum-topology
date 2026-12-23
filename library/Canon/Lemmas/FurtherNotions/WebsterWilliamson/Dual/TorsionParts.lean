import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernConstant
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledParts

/-!
# Constant sheaves on closed parts are torsion complexes

## Main results

* `FurtherNotions.WebsterWilliamson.isLevelTorsion_partTwist`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- The constant sheaf on a closed part of a quotient stack is a torsion complex. -/
theorem isLevelTorsion_partTwist {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] {S : QuotientStack k}
    (V : OpenPart S) (b : ℤ) : IsLevelTorsion ℓ (partTwist F ℓ V b) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] V false
  obtain ⟨e⟩ := nonempty_closedPart_single_iso (isOpenQuotient_toClosedPart
    (openSubstack_of_hom F V) (constantSheaf F ℓ ∅ b))
  refine IsLevelTorsion.of_iso ((isLevelTorsion_singleFunctor fun p n ↦ ?_).shift (2 * b))
    ((shiftFunctor _ (2 * b)).mapIso e.symm ≪≫
      ((closedPart F ℤ_[ℓ] V false).commShiftIso (2 * b)).symm.app _)
  obtain ⟨T, hT, h⟩ := exists_toClosedPart_eq n
  refine section_ext _ hT fun q f hf ↦ ?_
  obtain ⟨x, hx⟩ := h f hf
  have hx' : (ℓ : ℤ_[ℓ]) ^ p.unop.level • x = 0 := by
    rw [← Nat.sub_add_cancel f.level_le, pow_add, mul_smul, pow_level_smul_constantSheaf x,
      smul_zero]
  rw [map_smul, ← hx, ← map_smul, hx', map_zero, map_zero]

end FurtherNotions.WebsterWilliamson
