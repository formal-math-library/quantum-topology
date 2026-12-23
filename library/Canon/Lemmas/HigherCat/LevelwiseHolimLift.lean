import Canon.HigherCat.LevelwiseHolim.Cone

/-!
# Projections of the map given by a strict cone

The map into the homotopy limit that a strict cone gives has the components of the cone as its
projections.

## Main results

* `HigherCat.levelwiseHolim.lift_comp_π`.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ} {J : Type} [SmallCategory J]

set_option backward.isDefEq.respectTransparency false in
/-- The map of a strict cone followed by a projection is the component of the cone. -/
theorem levelwiseHolim.lift_comp_π (X : J ⥤ NUpleSimplicialSpace.{u} n)
    {Y : NUpleSimplicialSpace.{u} n} (c : (Functor.const J).obj Y ⟶ X) (j : J) :
    levelwiseHolim.lift X c ≫ levelwiseHolim.π X j = c.app j := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun z => ?_)
  show SSet.yonedaEquiv (CoherentFamily.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit
    ((constFamily (J := J) z).postcomp
      (Functor.whiskerRight c ((evaluation _ _).obj K)))) = _
  have h : CoherentFamily.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit
      ((constFamily (J := J) z).postcomp (Functor.whiskerRight c ((evaluation _ _).obj K))) =
        SSet.yonedaEquiv.symm z ≫ (c.app j).app K := by
    ext r a
    rfl
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end HigherCat
