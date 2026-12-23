import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Extensions to colours of satellite functors

Homotopy categories of complexes over an additive category have finite biproducts, so a satellite
functor extends to colours.

## Main results

* `FoamCat.exists_isColourExtension_of_isSatelliteFunctor`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

/-- A homotopy category of complexes over an additive category has finite biproducts. -/
theorem hasFiniteBiproducts_homotopyCategory (C : Type*) [Category C] [Preadditive C]
    [HasFiniteProducts C] {ι : Type} (c : ComplexShape ι) :
    HasFiniteBiproducts (HomotopyCategory C c) :=
  have : HasFiniteProducts (HomologicalComplex C c) := ⟨fun _ => inferInstance⟩
  have : HasFiniteProducts (HomotopyCategory C c) :=
    Functor.hasFiniteProducts_of_additive_of_essSurj (HomotopyCategory.quotient C c)
  HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type} [CommRing k]

/-- A satellite functor extends to colours. -/
theorem exists_isColourExtension_of_isSatelliteFunctor {r : ℕ} {u v : List Bool}
    {T : FramedTangle r u v}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) : ∃ Ψ, IsColourExtension (Φ ⋙ Ind.yoneda) Ψ :=
  have := hasFiniteBiproducts_homotopyCategory
    (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
  exists_isColourExtension Φ fun i X => (hΦ.1 i X).1

end FoamCat
