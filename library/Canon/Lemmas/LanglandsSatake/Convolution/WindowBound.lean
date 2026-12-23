import Canon.Lemmas.LanglandsSatake.Convolution.CompositionProfile
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows

/-!
# The bound for two windows

For modules `A`, `B` of the windows `(b, c)`, `(a, b)` the composite of their lifts to graphs is in
degrees at least `-d(b)`.

## Main results

* `LanglandsSatake.isGE_directImage_graphComp_windows`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} (hG : HopfAlgebra.IsReductive k H) {a b c : ℕ}

include hG

/-- **The composite of the lifts of two windows is in degrees at least `-d(b)`.** -/
theorem isGE_directImage_graphComp_windows
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (hab : a ≤ b) (hbc : b ≤ c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B) :
    ((directImage (graphComp ρ a b c)).obj ((singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((graphLift ρ b c).obj A)).obj
        ((graphLift ρ a b).obj B)))).IsGE (-(jetsDimension k H (2 * b) : ℤ)) :=
  isGE_directImage_graphComp_externalProduct hG P ρ hab hbc hA.1 hA.2.1 hB.1 hB.2.1

end LanglandsSatake

end
