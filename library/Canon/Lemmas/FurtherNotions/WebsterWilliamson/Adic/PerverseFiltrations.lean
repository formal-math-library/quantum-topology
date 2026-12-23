import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# Weight filtrations of shifted perverse sheaves

The quotients of two steps of a finite filtration are repeated extensions of the graded pieces. So a
weight filtration is that of a shifted perverse sheaf, if one shift makes all graded pieces perverse.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_iff_forall_graded`
-/

open CategoryTheory WebsterWilliamson Supplements.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Adic.RationalComplex S F E}

/-- A filtration with pure pieces is that of a shifted perverse sheaf if and only if one shift makes
the complex and all graded pieces perverse. -/
theorem isPerverse_iff_forall_graded (W : Adic.PureFiltration K) : W.IsPerverse ↔
    ∃ d : ℤ, Adic.IsPerverse (K⟦d⟧) ∧ ∀ i, Adic.IsPerverse ((W.graded i)⟦d⟧) :=
  exists_congr fun d ↦
    ⟨fun h ↦ ⟨Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso W.iso) (h _), fun _ ↦ h _⟩,
      fun h _ _ ↦ isPerverse_shift_quotient W.finite h.2⟩

end FurtherNotions.WebsterWilliamson
