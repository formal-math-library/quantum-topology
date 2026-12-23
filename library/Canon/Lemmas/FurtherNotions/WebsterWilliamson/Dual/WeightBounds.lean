import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FiltrationUniqueness

/-!
# Lower and upper bounds for the weights of a complex

On a smooth stack, a lower bound for the weights of a complex that is not zero is at most an upper
bound, if a shift makes the complex perverse.

## Main results

* `FurtherNotions.WebsterWilliamson.le_of_hasWeight`
-/

open CategoryTheory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson ZeroObject

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem hasGenericDuals_of_isZero {X : Weil.RationalComplex S F E} (hX : IsZero X) (d v : ℤ) :
    HasGenericDuals F E d v X := fun U _ _ hU _ _ ↦ by
  obtain ⟨V, hV⟩ := exists_openPart_eq_top S
  exact ⟨V, fun h ↦ hU.1 (top_le_iff.1 (hV ▸ h)), fun _ _ _ ↦
    ⟨fun _ _ _ ↦ (Functor.map_isZero _ (Functor.map_isZero _ hX)).unop,
      fun _ _ _ ↦ .of_isZero (Functor.map_isZero _ (Functor.map_isZero _ hX)).unop⟩⟩

/-- A lower bound for the weights of a complex that is perverse up to a shift and not zero is at
most an upper bound. -/
theorem le_of_hasWeight {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    {x : S.Points T} (hx : IsAtlas x) (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)
    {K : Weil.RationalComplex S F E} (hK : ¬ IsZero K) {d : ℤ}
    (h : Weil.HasLattice (HasPerverseDegrees ℓ) (K⟦d⟧)) {a b : ℤ} (ha : HasDualWeights a K)
    (hb : Weil.HasWeightLE b K) : a ≤ b := by
  by_contra! hab
  have h₀ := isZero_zero (Weil.RationalComplex S F E)
  exact hK (isZero_of_hasGenericBounds hx hS hd hG (contractible_distinguished₁ K)
    (contractible_distinguished₁ K) (contractible_distinguished K) (Category.comp_id _)
      (hasGenericBounds_of_isZero h₀ d b) (.of_hasPerverseDegrees h hb le_rfl) h
        (hasPerverseDegrees_of_isZero ((shiftFunctor _ d).map_isZero h₀)) (ha.mono hab)
          (hasGenericDuals_of_isZero h₀ d _))

end FurtherNotions.WebsterWilliamson
