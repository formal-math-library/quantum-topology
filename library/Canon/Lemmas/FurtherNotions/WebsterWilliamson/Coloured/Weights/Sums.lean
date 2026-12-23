import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Orthogonality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupportSums

/-!
# The weights of sums of complexes

A finite sum of complexes is pure, if the weights of the summands have the upper bounds of a pure
complex and their sections with support in closed substacks are pure.

## Main results

* `FurtherNotions.WebsterWilliamson.isPure_ofLattice_of_iso`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson ZeroObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- The weights of the values of an additive functor on finite sums. -/
theorem hasPointwiseWeights_biproduct {R : Type} [CommRing R] [IsDomain R] [CharZero R] {A : Set ℤ}
    {C : Type*} [Category* C] [Preadditive C] (G : C ⥤ WeilSystem S F R) [G.Additive] {ι : Type}
    [Finite ι] {X : ι → C} [HasBiproduct X] (h : ∀ i, HasPointwiseWeights (G.obj (X i)) A) :
    HasPointwiseWeights (G.obj (⨁ X)) A := by
  let P := HasFiniteFiltration (hasPureWeight S F R A)
  have : P.ContainsZero := ⟨0, isZero_zero _, hasFiniteFiltration_of_isZero (isZero_zero _)⟩
  have := isClosedUnderFiniteProducts_of_extensions P
  have := G.hasBiproduct_of_preserves X
  exact P.prop_of_iso (G.mapBiproduct X).symm (P.prop_of_isLimit_fan (biproduct.isLimit _) h)

/-- A finite sum of pure complexes is pure. -/
theorem isPure_ofLattice_of_iso [S.IsAlgebraic] [Fact S.HasSmoothSpace] {ℓ : ℕ} [Fact ℓ.Prime]
    [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)
    {L : (Adic.constructibleComplex S F E).FullSubcategory} {ι : Type} [Finite ι]
    {X : ι → Plus (WeilSystem S F (IntegerRing E))} [HasBiproduct X]
    (e : (adicι S F E).mapDerivedPlus.obj L.obj ≅ ⨁ X) {v : ℤ}
    (h : ∀ i j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj (X i)) (Set.Iic (v + j)))
    (h' : ∀ i, HasPureSupport S F E v (X i)) : Adic.IsPure v ((Adic.ofLattice S F E).obj L) :=
  isPure_ofLattice
    (fun j ↦ (hasPointwiseWeights_biproduct _ (h · j)).of_iso ((Plus.homologyFunctor _ j).mapIso e))
    fun j ↦ ((ObjectProperty.prop_of_iso _ e.symm
      (hasPureSupport_biproduct h')).hasStalkWeights_dualHomology hS hG
        ((toWeilLattice S F E).obj L).property j).hasPointwiseWeights (by simp [sub_eq_neg_add])

end FurtherNotions.WebsterWilliamson
