import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualComparison

/-!
# The weights of the Verdier dual of a constructible complex

## Main results

* `WebsterWilliamson.Adic.hasChartWeights_iff`: the Verdier dual of a constructible complex has the
  weights of the dual of the complex of Weil systems.
-/

open CategoryTheory DerivedCategory Opposite

namespace WebsterWilliamson.Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A constructible complex has weights at least `v`, if and only if the complex of Weil systems
does. -/
theorem hasChartWeights_iff {v : ℤ} {L : Plus (ModuleSystem S F E)}
    (hL : constructibleComplex S F E L) :
    Weil.HasChartWeights ℓ v ((adicι S F E).mapDerivedPlus.obj L) ↔
      ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
        (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
          HasPointwiseWeights ((verdierDual F E hx j).obj (op L)) (Set.Iic (-v + j)) :=
  forall₃_congr fun _ _ _ ↦ forall₄_congr fun _ _ _ hx ↦ forall_congr' fun _ ↦
    (hasPointwiseWeights_verdierDual_iff hx hL Set.nonempty_Iic).symm

end WebsterWilliamson.Adic
