import Canon.Lemmas.CategoryTheory.LocalizationAdjunction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.HomotopyLocalization
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrictAdjunction

/-!
# The homotopy category is a localization of the strictly equivariant factorizations

Every factorization is isomorphic up to homotopy to its strict form, which is right adjoint to the
inclusion of the strictly equivariant factorizations.  So the homotopy category of all factorizations
arises from the strictly equivariant ones by inverting maps.

## Main results

* `FurtherNotions.isLocalization_strictInclusion`.
-/

noncomputable section

open CategoryTheory MatrixFactorization FurtherTheory.EquivariantSplitting

namespace FurtherNotions

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)
  (F : S.Point → ℂ)

/-- **The homotopy category of factorizations is a localization** of the category of strictly
equivariant ones, at the maps that have an inverse up to homotopy. -/
instance isLocalization_strictInclusion : (strictInclusion S F).IsLocalization
    ((MorphismProperty.isomorphisms _).inverseImage (strictInclusion S F)) :=
  have := OblomkovRozansky.isLocalization_functor S F
  (strictFormAdjunction S F).isLocalization_comp _ fun X => by
    rw [strictFormAdjunction_counit_app]
    exact isIso_fromStrict X

end FurtherNotions
