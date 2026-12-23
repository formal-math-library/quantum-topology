import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.VanishingObjects

/-!
# Direct images of `ℓ`-adic systems from a chart are exact

## Main results

* `WebsterWilliamson.Adic.chartImage F E hx` is exact.
-/

open CategoryTheory Limits FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

instance : PreservesFiniteLimits (chartImage F E hx) :=
  have : PreservesFiniteLimits ((IsModule ℓ).ι ⋙ Weil.chartImage F hx (IntegerRing E)) :=
    inferInstance
  preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (chartImage F E hx) :=
  have : PreservesFiniteColimits ((IsModule ℓ).ι ⋙ Weil.chartImage F hx (IntegerRing E)) :=
    inferInstance
  preservesFiniteColimits_lift _ _ _

end WebsterWilliamson.Adic
