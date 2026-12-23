import Canon.InfinityCat.EnvelopingAlgebra.ModuleCategory
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions

/-!
# Modules given by strict families of presentable infinity-categories

Let the infinity-categories of a left module be given by a natural transformation between functors
from the opposite of the simplex category to families of presentable infinity-categories.  Then the
diagram of the module is the strict diagram of the products of these families.

## Main definitions and results

* `InfinityCat.products θ`: the products of the families of a natural transformation `θ`.
* `InfinityCat.moduleDiagram_eq_strictDiagram`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

variable {F F' : (DeltaN.{1} 1)ᵒᵖ ⥤ PresentableFamily.subcategory.{w, 0}.Obj} (θ : F ⟶ F')

/-- The products of the families of a natural transformation, with the last coordinate for its
source and its target. -/
def products : (DeltaN.{0} 1)ᵒᵖ × Fin 2 ⥤ CatObj.{0} :=
  Functor.prod' (CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.fst _ _ ⋙ DeltaN.changeUniverse.{1, 0} 1) ⋙
    transformationFunctor θ ⋙
      CoherentNerve.underlying PresentableFamily.subcategory.{w, 0}.inclusion ⋙
        CoherentNerve.underlying CatFamily.product

/-- The map from the source to the target. -/
theorem products_map_raise (i : (DeltaN.{0} 1)ᵒᵖ) :
    (products θ).map (FurtherNotions.AssociatedMap.raise i) = (CoherentNerve.underlying
      CatFamily.product).map ((CoherentNerve.underlying
        PresentableFamily.subcategory.{w, 0}.inclusion).map
          (θ.app ((DeltaN.changeUniverse.{1, 0} 1).obj i))) := by
  refine congrArg (fun φ => (CoherentNerve.underlying CatFamily.product).map
    ((CoherentNerve.underlying PresentableFamily.subcategory.{w, 0}.inclusion).map φ)) ?_
  exact (congrArg (θ.app _ ≫ ·) (F'.map_id _)).trans (Category.comp_id _)

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} {U : V ⟶ PrLTensor.{w, 0}}
  {N : NDelta.{1} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{1} 1)) : SSet.{1})}

/-- **The diagram of a strict module** is the strict diagram of the products. -/
theorem moduleDiagram_eq_strictDiagram
    (h : (β_ _ _).hom ≫ MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst _ _ ≫ U =
      nerveHomotopy θ ≫ CoherentNerve.ofNerve _) :
    moduleDiagram q U N =
      SSet.uliftFunctor.{1, 0}.map (KanExtension.timesJoin (DeltaN.{0} 1)ᵒᵖ 1) ≫
        strictDiagram (products θ) := by
  have h' : moduleDiagram q U N = (LeftStraighten.Family.uliftTensorIso (NDelta.{0} 1) ⦋1⦌).inv ≫
      liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ (nerveHomotopy θ ≫
        CoherentNerve.ofNerve _) ≫ PrLTensor.inclusion ≫ CatInftyTimes.product := by
    rw [← h]
    rfl
  rw [h']
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  refine (CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans ?_
  rfl

end InfinityCat
