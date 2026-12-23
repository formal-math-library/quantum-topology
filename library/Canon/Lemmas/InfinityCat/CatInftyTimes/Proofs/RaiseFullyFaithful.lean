import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.CatInftyTimes.NextUniverse
import Canon.Lemmas.InfinityCat.CoherentFullFaithful
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful

/-!
# Families of infinity-categories in the next universe form a full part

The families of infinity-categories of a universe are their lifts to the next one, with the same
mapping objects.  So the Cartesian operad of a universe is a full part of that of the next.

## Main result

* `InfinityCat.CatInftyTimes.isFullyFaithful_raise`
-/

universe w

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve

noncomputable section

namespace InfinityCat

namespace CatFamily

/-- The functor from the lifts. -/
def ofLifts : CoherentNerve.FunctorAcross lifts.{w}.Obj CatFamily.{w} where
  obj := ULift.down
  map {X Y d} s := (uliftEquiv.{w + 1} X.down Y.down d).symm s.1
  map_map _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

end CatFamily

namespace CatInftyTimes

/-- The families of infinity-categories of a universe are their lifts. -/
def liftsIso :
    SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w} ≅ SimplicialNerve CatFamily.lifts.{w}.Obj :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := CatFamily.onLifts.app d
      invFun := fun S => ⟨CatFamily.ofLifts.onSimplex S⟩
      left_inv := fun S => ULift.ext _ _
        (CatFamily.toLifts.onSimplex_onSimplex _ (fun _ => rfl) S.down)
      right_inv := CatFamily.ofLifts.onSimplex_onSimplex _ fun _ => rfl })
    fun f => CatFamily.onLifts.naturality f

/-- **The families of infinity-categories of a universe are a full part of those of the next.** -/
theorem isFullyFaithful_raise : IsFullyFaithful raise.{w} := by
  have : Quasicategory CatInftyTimes.{w} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w}))
  have : Quasicategory CatInftyTimes.{w + 1} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w + 1}))
  have : Quasicategory (SimplicialNerve CatFamily.lifts.{w}.Obj) := quasicategory_of_iso liftsIso
  have h : liftsIso.hom ≫ mapOfEnriched CatFamily.lifts.{w}.inclusion = raise := by
    ext d S
    exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
  rw [← h]
  exact isFullyFaithful_comp_of_quasicategory (isEquivalence_of_isIso _).isFullyFaithful_mapSpace
    (isFullyFaithful_mapOfEnriched_of_isIso CatFamily.lifts.{w}.inclusion fun X Y =>
      inferInstanceAs (IsIso (⊤ : (sHom _ _ : SSet.{w + 1}).Subcomplex).ι))

end CatInftyTimes

end InfinityCat

end
