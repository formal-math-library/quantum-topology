import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ImageMaps
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The Verdier dual of an inverse image

A smooth map of quotient stacks takes the charts of its source to charts of its target. There, the
Verdier dual of the inverse image of a complex is that of the complex.

## Main definitions

* `FurtherNotions.WebsterWilliamson.verdierDualMapIso`: the Verdier dual of an inverse image.
-/

open CategoryTheory Functor DerivedCategory WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) {B : Type} [CommRing B] [Algebra k B]
  {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- The direct images from the charts of the inverse image of an `ℓ`-adic system. -/
def adicChartImageMapIso :
    Adic.chartImage F E (hφ hx) ≅ adicInverseImage F hφ E ⋙ Adic.chartImage F E hx :=
  ((Adic.IsModule ℓ).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (Adic.IsModule ℓ).ι (chartImageMapIso hφ F hx (IntegerRing E)))

/-- The Verdier dual of the inverse image of a complex, on a chart. -/
def verdierDualMapIso (j : ℤ) :
    (adicInverseImage F hφ E).mapDerivedPlus.op ⋙ Adic.verdierDual F E hx j ≅
      Adic.verdierDual F E (hφ hx) j :=
  isoWhiskerRight (NatIso.op (rightDerivedExactIso (Adic.chartImage F E (hφ hx)) ≪≫
      NatIso.mapDerivedPlus (adicChartImageMapIso hφ F E hx) ≪≫ mapDerivedPlusComp _ _ ≪≫
        isoWhiskerLeft _ (rightDerivedExactIso (Adic.chartImage F E hx)).symm))
    ((Adic.extSystem (affineStack k B) F E j).flip.obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf (affineStack k B) F E)))

end FurtherNotions.WebsterWilliamson
