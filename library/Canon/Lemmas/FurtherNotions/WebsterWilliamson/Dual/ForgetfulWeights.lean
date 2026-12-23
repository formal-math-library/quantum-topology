import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartDuals
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Retractions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SpaceCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VerdierWeights
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse.Forget

/-!
# The weights of the dual and the forgetful functor

Let an affine algebraic group act on a variety. A complex on the quotient stack has weights at least
`v`, if and only if the underlying complex on the variety has. For the charts of the variety are
charts of the quotient, and every chart of the quotient has a smooth cover by such charts, with a
section.

## Main results

* `RefinedNotions.hasChartWeights_of_space`: complexes of Weil systems.
* `RefinedNotions.forall_hasPointwiseWeights_verdierDual_forgetGroup_iff`: constructible complexes.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} {v : ℤ}

/-- A complex on an algebraic quotient stack has weights at least `v`, if its inverse image on the
space has. -/
theorem hasChartWeights_of_space {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {K : Plus (WeilSystem S F O)} (hK : cohomologyProperty (cartesianSystem S F O) K)
    (h : HasChartWeights ℓ v
      ((Weil.inverseImage F S.isSmooth_fromSpace O).mapDerivedPlus.obj K)) :
    HasChartWeights ℓ v K := by
  intro B _ _ _ I x hx j
  obtain ⟨C, _, _, _, u, e, y, g, hu, he, hy, hg⟩ := exists_space_chart hx
  obtain ⟨i⟩ := nonempty_dualHomology_baseChange_iso (ℓ := ℓ) S.isSmooth_fromSpace hK hu rfl hx hy
    hg j
  exact hasPointwiseWeights_of_inverseImage hu he ((h C (I.map u) y hy j).of_iso i)

variable [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- **The weights of the dual and the forgetful functor**: the Verdier dual of a constructible
complex on the quotient of a variety by a group has weights at most `-v` on all charts, if and only
if that of the underlying complex on the variety has. -/
theorem forall_hasPointwiseWeights_verdierDual_forgetGroup_iff
    (L : (Adic.constructibleComplex S F E).FullSubcategory) :
    (∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
      (x : S.spaceStack.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
        HasPointwiseWeights ((Adic.verdierDual F E hx j).obj
          (op ((Adic.forgetGroup S F E).obj L).obj)) (Set.Iic (-v + j))) ↔
      ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
        (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
          HasPointwiseWeights ((Adic.verdierDual F E hx j).obj (op L.obj)) (Set.Iic (-v + j)) := by
  refine ⟨fun h ↦ ?_, fun h B _ _ _ I x hx j ↦ (h B I _ (S.isSmooth_fromSpace hx) j).of_iso
    ((verdierDualMapIso S.isSmooth_fromSpace F E hx j).app (op L.obj))⟩
  rw [← Adic.hasChartWeights_iff L.property]
  exact hasChartWeights_of_space (cohomologyProperty_cartesianSystem
    (latticeComplex_mapDerivedPlus S F E L)) ((HasChartWeights ℓ v).prop_of_iso
      ((((adicInverseImage F S.isSmooth_fromSpace E).mapDerivedPlusComp (adicι _ F E)).symm ≪≫
        (adicι S F E).mapDerivedPlusComp (Weil.inverseImage F S.isSmooth_fromSpace _)).app L.obj)
          ((Adic.hasChartWeights_iff ((Adic.forgetGroup S F E).obj L).property).2 h))

end RefinedNotions
