import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CatInftyTimes.Universe
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Infinity-categories in the next universe

The infinity-categories of a universe are infinity-categories of each larger one, and their
products are the same there.

## Main definitions and results

* `InfinityCat.CatObj.ulift`: the lifts to a larger universe, as a simplicial functor.
* `InfinityCat.CatInfty.raise`: the small infinity-categories among those of the next universe.
* `InfinityCat.areNaturallyEquivalent_raise_product`: products in the next universe.
-/

universe v u w

open CategoryTheory Simplicial SimplicialCategory Opposite

noncomputable section

namespace InfinityCat

namespace CatObj

/-- Functors between lifts to a larger universe. -/
def uliftHomIso (A B : SSet.{u}) : SSet.uliftFunctor.{v}.obj (sHom A B) ≅
    sHom (SSet.uliftFunctor.{v}.obj A) (SSet.uliftFunctor.{v}.obj B) :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun s :=
        { app c f := ↾fun x => ⟨CatFamily.evalSimplex s.down c f x.down⟩
          naturality g f := by
            ext x
            exact congrArg ULift.up (ConcreteCategory.congr_hom
              (Functor.HomObj.naturality s.down g f) x.down) }
      invFun t :=
        ⟨{  app c f := ↾fun x => (CatFamily.evalSimplex t c f ⟨x⟩).down
            naturality g f := by
              ext x
              exact congrArg ULift.down (ConcreteCategory.congr_hom
                (Functor.HomObj.naturality t g f) ⟨x⟩) }⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The lift of an infinity-category to a larger universe. -/
def uliftObj (X : CatObj.{u}) : CatObj.{max u v} :=
  (⟨SSet.uliftFunctor.{v}.obj X.carrier, inferInstance⟩ : SSet.QCat.{max u v})

/-- Infinity-categories in a larger universe. -/
def ulift : CoherentNerve.FunctorAcross CatObj.{u} CatObj.{max u v} where
  obj := uliftObj.{v}
  map {X Y d} s := ⟨(uliftHomIso.{v} X.carrier Y.carrier).hom.app d ⟨s.1⟩,
    (SSet.Ulift.mem_core_iff_of_iso (uliftHomIso.{v} _ _) _).2 s.2⟩
  map_map _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

end CatObj

/-- The small infinity-categories among all. -/
def CatInfty.raise : SSet.uliftFunctor.{w + 2}.obj CatInfty.{w} ⟶ CatInfty.{w + 1} where
  app _ := ↾fun S => CatObj.ulift.{w + 1}.onSimplex S.down
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun S =>
    CatObj.ulift.{w + 1}.onSimplex_map f.unop S.down

namespace CatFamily

/-- The families of lifts of small infinity-categories. -/
abbrev lifts : SimplicialSubcategory CatFamily.{w + 1} (ULift.{w + 2} CatFamily.{w}) :=
  CoherentNerve.FunctorAcross.full fun X => uliftObj.{w + 1} X.down

/-- The functor to the lifts. -/
def toLifts : CoherentNerve.FunctorAcross CatFamily.{w} lifts.{w}.Obj where
  obj := ULift.up
  map s := ⟨ulift.{w + 1}.map s, trivial⟩
  map_map θ s := Subtype.ext (ulift.{w + 1}.map_map θ s)
  map_id X d := Subtype.ext ((ulift.{w + 1}.map_id X d).trans
    (congrArg (fun φ => φ.app d PUnit.unit) (lifts.inclusion.map_id (ULift.up X))).symm)
  map_comp s t := Subtype.ext (ulift.{w + 1}.map_comp s t)

/-- The lifts, as a map of coherent nerves. -/
def onLifts : SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w} ⟶ SimplicialNerve lifts.{w}.Obj where
  app _ := ↾fun S => toLifts.onSimplex S.down
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun S => toLifts.onSimplex_map f.unop S.down

/-- The lifts of the products. -/
def liftedProduct : EnrichedFunctor SSet.{w + 1} lifts.{w}.Obj CatObj.{w + 1} where
  obj X := CatObj.uliftObj.{w + 1} (productObj X.down)
  map X Y :=
    { app d := ↾fun s => CatObj.ulift.{w + 1}.map
        ((productMap X.down Y.down).app d ((uliftEquiv.{w + 1} X.down Y.down d).symm s.1))
      naturality _ _ _ := rfl }
  map_id X := by
    ext d ⟨⟩
    exact Subtype.ext (Functor.functorHom_ext fun c f => rfl)
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    exact Subtype.ext (Functor.functorHom_ext fun c f => rfl)

/-- The product of the lifts is the lift of the product. -/
def liftedProductIso (X : CatFamily.{w}) :
    piSSet (fun i => SSet.uliftFunctor.{w + 1}.obj (X.member i)) ≅
      SSet.uliftFunctor.{w + 1}.obj (piSSet X.member) :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun x := ⟨fun i => (x i).down⟩
      invFun x i := ⟨x.down i⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem isNatural_liftedProductIso :
    CoherentNerve.IsNatural (F₀ := lifts.inclusion.comp SSet product) (F₁ := liftedProduct)
      fun X : lifts.{w}.Obj => (liftedProductIso X.down).hom :=
  fun _ _ _ _ => Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)

end CatFamily

open CatFamily CoherentNerve in
/-- **The product of small infinity-categories is their product in the next universe.** -/
theorem areNaturallyEquivalent_raise_product :
    AreNaturallyEquivalent (CatInftyTimes.raise.{w} ≫ CatInftyTimes.product)
      (SSet.uliftFunctor.{w + 2}.map CatInftyTimes.product ≫ CatInfty.raise) := by
  have h₀ : onLifts ≫ mapOfEnriched (lifts.inclusion.comp SSet product) =
      CatInftyTimes.raise ≫ CatInftyTimes.product := by
    ext d S
    exact enrichedFunctor_ext_of_sigma fun i j e s => rfl
  have h₁ : onLifts ≫ mapOfEnriched liftedProduct =
      SSet.uliftFunctor.{w + 2}.map CatInftyTimes.product ≫ CatInfty.raise := by
    ext d S
    exact enrichedFunctor_ext_of_sigma fun i j e s => rfl
  rw [← h₀, ← h₁]
  exact (areNaturallyEquivalent_mapOfEnriched _ _ _ isNatural_liftedProductIso fun X =>
    isEquivalence_of_isIso (X := piSSet fun i => SSet.uliftFunctor.{w + 1}.obj (X.down.member i))
      (liftedProductIso X.down).hom).comp_left _

end InfinityCat

end
