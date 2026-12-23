/-
Preserved limits as preserved colimits of the opposites.
-/
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones

/-!
# Preserved totalisations and preserved realisations of opposites

A cosimplicial object has a totalisation that `F` preserves exactly when the simplicial object of
the opposite that it is has a geometric realisation that `Fᵒᵖ` preserves.

## Main results

* `InfinityCat.hasPreservedTotalization_iff_opposite`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A cosimplicial object of a quasicategory has a totalisation that `F` preserves exactly when
the simplicial object of the opposite that it is has a realisation that `Fᵒᵖ` preserves. -/
theorem hasPreservedTotalization_iff_opposite [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    (V : CosimplicialObjectIn X) :
    HasPreservedTotalization F V ↔
      HasPreservedRealization (opFunctor.map F) (opSimplicialObject V) :=
  exists_limitCone_iff_opposite F V

end InfinityCat
