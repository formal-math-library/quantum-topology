import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.FurtherNotions.YonedaRigid.SingularProducts
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# Simplicial categories with Kan mapping objects

The singular complexes of the realisations of the mapping objects of a simplicial category are the
mapping objects of a simplicial category with the same objects.  They are Kan complexes, and the
unit is a simplicial functor to them that is a weak equivalence on mapping objects.

## Main definitions and results

* `FurtherNotions.YonedaRigid.Realised C`: the simplicial category.
* `FurtherNotions.YonedaRigid.toRealised C`: the simplicial functor to it.
* `FurtherNotions.YonedaRigid.isWeakEquivalence_toRealised_map`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
open Opposite SSet

noncomputable section

namespace FurtherNotions.YonedaRigid

attribute [local instance] monoidalSingular

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The simplicial category with the singular complexes of the realisations of the mapping objects
as mapping objects. -/
def Realised : Type u :=
  ForgetEnrichment SSet.{v} (TransportEnrichment singular.{v} C)

/-- Its maps are the points of these mapping objects. -/
instance : Category.{v} (Realised C) :=
  inferInstanceAs (Category (ForgetEnrichment SSet.{v} (TransportEnrichment singular.{v} C)))

/-- The mapping objects. -/
instance : SimplicialCategory (Realised C) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{v}
    (ForgetEnrichment SSet.{v} (TransportEnrichment singular.{v} C)))

/-- Its mapping objects are Kan complexes. -/
instance (X Y : Realised C) : KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex (TopCat.toSSet.obj _))

/-- The unit commutes with products. -/
theorem unit_tensor (A B : SSet.{v}) : (sSetTopAdj.unit.app A ⊗ₘ sSetTopAdj.unit.app B) ≫
    Functor.LaxMonoidal.μ singular A B = sSetTopAdj.unit.app (A ⊗ B) := by
  rw [← cancel_mono (Functor.Monoidal.μIso singular A B).inv, Category.assoc]
  change _ ≫ Functor.LaxMonoidal.μ _ _ _ ≫ Functor.OplaxMonoidal.δ _ _ _ =
    _ ≫ Functor.OplaxMonoidal.δ _ _ _
  rw [Functor.Monoidal.μ_δ, Category.comp_id]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tensorHom_fst, Category.assoc, Functor.OplaxMonoidal.δ_fst]
    exact sSetTopAdj.unit.naturality (fst A B)
  · rw [tensorHom_snd, Category.assoc, Functor.OplaxMonoidal.δ_snd]
    exact sSetTopAdj.unit.naturality (snd A B)

/-- The unit at a point. -/
theorem unit_tensorUnit :
    Functor.LaxMonoidal.ε singular.{v} = sSetTopAdj.unit.app (𝟙_ SSet.{v}) := by
  rw [← cancel_mono (Functor.Monoidal.εIso singular.{v}).inv]
  exact toUnit_unique _ _

/-- The unit, as a simplicial functor. -/
def toRealised : EnrichedFunctor SSet.{v} C (Realised C) where
  obj X := ForgetEnrichment.of SSet.{v} (C := TransportEnrichment singular.{v} C) X
  map X Y := sSetTopAdj.unit.app (X ⟶[SSet.{v}] Y)
  map_id X := (sSetTopAdj.unit.naturality (eId SSet.{v} X)).trans
    (congrArg (· ≫ singular.map (eId SSet.{v} X)) unit_tensorUnit.symm)
  map_comp X Y Z := by
    refine (sSetTopAdj.unit.naturality (eComp SSet.{v} X Y Z)).trans
      ((congrArg (· ≫ singular.map (eComp SSet.{v} X Y Z)) (unit_tensor _ _).symm).trans ?_)
    exact Category.assoc _ _ _

/-- The unit is a weak equivalence on mapping objects. -/
theorem isWeakEquivalence_toRealised_map (X Y : C) :
    HigherCat.IsWeakEquivalence ((toRealised C).map X Y) :=
  CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _

end FurtherNotions.YonedaRigid
