import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothCharts

/-!
# The weights of the dual on a smooth stack

A scheme with a smooth map to a smooth stack is smooth. The dual of a complex on the stack commutes
with smooth inverse images, and its weights agree with those of the dual of the direct image from a
smooth closed subscheme. So the dual has on all charts the weights that it has on the stack.

## Main results

* `WebsterWilliamson.Weil.hasChartWeights_of_dualHomology`
* `WebsterWilliamson.Adic.hasChartWeights_of_dualHomology`: constructible complexes.
-/

open CategoryTheory DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {v : ℤ}

namespace Weil

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {K : Plus (WeilSystem S F O)}

/-- **The weights of the dual on the charts of a smooth stack.** -/
theorem hasChartWeights_of_dualHomology (hS : S.HasSmoothSpace)
    (hK : cohomologyProperty (cartesianSystem S F O) K)
    (h : ∀ j, HasPointwiseWeights ((dualHomology S F O ℓ j).obj (op K)) (Set.Iic (-v + j))) :
    HasChartWeights ℓ v K := by
  intro B _ _ _ I x hx j
  have : Algebra.FiniteType k (B ⧸ I) := .of_surjective (Ideal.Quotient.mkₐ k I)
    Ideal.Quotient.mk_surjective
  have : Algebra.Smooth k (B ⧸ I) := hS.smooth hx
  have h' := RefinedNotions.hasPointwiseWeights_dualHomology_chartImage
    (cohomologyProperty_cartesianSystem_inverseImage (isSmooth_ofPoint hx) hK)
      (fun j ↦ hasPointwiseWeights_dualHomology_inverseImage (isSmooth_ofPoint hx) hK (h j)) j
  let e := NatIso.mapDerivedPlus (ofPointIso F hx O) ≪≫ Functor.mapDerivedPlusComp _ _
  exact h'.of_iso ((dualHomology (affineStack k B) F O ℓ j).mapIso (e.app K).symm.op)

end Weil

/-- **The weights of the dual of a constructible complex** on the charts of a smooth stack. -/
theorem Adic.hasChartWeights_of_dualHomology [S.IsAlgebraic] [Fact S.HasSmoothSpace]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {L : Plus (ModuleSystem S F E)} (hL : constructibleComplex S F E L)
    (h : ∀ j, HasPointwiseWeights ((Weil.dualHomology S F (IntegerRing E) ℓ j).obj
      (op ((adicι S F E).mapDerivedPlus.obj L))) (Set.Iic (-v + j))) :
    Weil.HasChartWeights ℓ v ((adicι S F E).mapDerivedPlus.obj L) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  exact Weil.hasChartWeights_of_dualHomology Fact.out (cohomologyProperty_cartesianSystem
    (latticeComplex_mapDerivedPlus S F E ⟨L, hL⟩)) h

end WebsterWilliamson
