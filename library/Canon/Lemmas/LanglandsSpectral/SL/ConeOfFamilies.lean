import Canon.LanglandsStatement.RestrictionFamily

/-!
# Maps of cones on families of restrictions

The map of a family of restrictions given by a cone is compatible with maps of diagrams and with
maps of the cone point.

## Main results

* `LanglandsSpectral.restrictionFamilyCone_map`: after a map of diagrams.
* `LanglandsSpectral.whiskerRight_restrictionFamilyCone`: after a map of the cone points.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {I : Type w} [SmallCategory I] {C C' : SSet.{w}} {D D' : I ⥤ SSet.{w}}

/-- A cone followed by a map of diagrams gives the composite map. -/
theorem restrictionFamilyCone_map (α : (Functor.const _).obj C ⟶ D) (β : D ⟶ D') :
    restrictionFamilyCone α ≫ restrictionFamilyMap β = restrictionFamilyCone (α ≫ β) :=
  rfl

/-- A map of cone points followed by a cone gives the composite map. -/
theorem whiskerRight_restrictionFamilyCone (f : C' ⟶ C) (α : (Functor.const _).obj C ⟶ D) :
    f ▷ (nerve I).op ≫ restrictionFamilyCone α =
      restrictionFamilyCone ((Functor.const I).map f ≫ α) := by
  ext n p
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact congrArg _ (NatTrans.naturality_apply f _ p.1).symm

end LanglandsSpectral

end
