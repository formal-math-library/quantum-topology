import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleObject
import Canon.Published2.TwoDimBordism.CircleObject

/-!
# The circle as a monoid and as a comonoid

The proofs and the official library both make the circle a monoid object and a comonoid object of
the oriented bordism category of dimension two, with the pairs of pants and the discs.  The
equivalence of the two bordism categories carries one structure to the other, along the
identification of the two circles.

## Main results

* `Published2.Links.TwoDim.isMonHom_circleIso`: the monoids.
* `Published2.Links.TwoDim.isComonHom_circleIso`: the comonoids.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Obj

noncomputable section

namespace Published2.Links.TwoDim

open Bordism

attribute [local instance] Canon.TQFT.circleMonObj Canon.TQFT.circleComonObj
  TwoDimBordism.circleMonObj TwoDimBordism.circleComonObj Functor.obj.instComonObj

/-- **The circle as a monoid object**: the identification of the official circle with that of the
proofs is an isomorphism of monoid objects. -/
theorem isMonHom_circleIso : IsMonHom circleIso.hom where
  one_hom := ε_comp_map_discFromHom.symm
  mul_hom := circleIso_comp_map_pantsMulHom.symm

/-- **The circle as a comonoid object**: the identification of the official circle with that of the
proofs is an isomorphism of comonoid objects. -/
theorem isComonHom_circleIso : IsComonHom circleIso.hom where
  hom_counit := (reassoc_of% circleIso_comp_map_discToHom) _ |>.trans <|
    (congrArg (BordismB.Hom.mk BordismB.cap ≫ ·) (Functor.Monoidal.ε_η (toOfficial 1))).trans
      (Category.comp_id _)
  hom_comul := (reassoc_of% circleIso_comp_map_pantsComulHom) _ |>.trans <|
    congrArg (BordismB.Hom.mk BordismB.copants ≫ ·) <|
      (congrArg ((circleIso.hom ⊗ₘ circleIso.hom) ≫ ·)
        (Functor.Monoidal.μ_δ (toOfficial 1) _ _)).trans (Category.comp_id _)

end Published2.Links.TwoDim
