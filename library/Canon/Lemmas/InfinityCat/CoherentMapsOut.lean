import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.CoherentStrictCoconeMaps
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The maps out of an object, as a simplicial functor to Kan complexes

In a simplicial category with Kan mapping objects the maps out of an object form a simplicial
functor to Kan complexes, with the identity as a point of its value at the object.

## Main definitions

* `CoherentNerve.mapsOutFunctor V`: the simplicial functor `S ↦ Map(V, S)`.
* `CoherentNerve.mapsOutPoint V`: the point given by the identity.
-/

universe v

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

noncomputable section

namespace CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] (V : C)

/-- Composition with a simplex of maps, on the maps out of an object. -/
def mapsOutMap {S T : C} {d : SimplexCategoryᵒᵖ} (f : (sHom S T).obj d) :
    (sHom (sHom V S) (sHom V T)).obj d where
  app c θ := ↾fun x => sComp x ((sHom S T).map θ f)
  naturality {c c'} g θ := by
    ext x
    refine Eq.trans ?_ (sComp_map g x _).symm
    exact congrArg (sComp _) ((sHom S T).map_comp_apply θ g f)

/-- The maps out of an object. -/
def mapsOutFunctor :
    EnrichedFunctor SSet.{v} C (ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y)
    where
  obj S := ⟨sHom V S, inferInstance⟩
  map S T :=
    { app := fun _ => ↾fun f => mapsOutMap V f
      naturality := fun d d' g => by
        ext f
        refine Functor.functorHom_ext fun c θ => ?_
        ext x
        exact congrArg (sComp x) ((sHom S T).map_comp_apply g θ f).symm }
  map_id S := by
    apply (SSet.unitHomEquiv _).injective
    refine Functor.functorHom_ext fun c θ => ?_
    ext x
    show sComp x ((sHom S S).map θ (sId S _)) = x
    rw [show (sHom S S).map θ (sId S _) = sId S c from
      (congrArg ((sHom S S).map θ) (constSimplex_id S _).symm).trans
        ((map_constSimplex (𝟙 S) θ).trans (constSimplex_id S c)), sComp_id]
  map_comp S T U := by
    ext d ⟨f, g⟩
    refine Functor.functorHom_ext fun c θ => ?_
    ext x
    exact (congrArg (sComp x) (sComp_map θ f g)).trans (sComp_assoc _ _ _).symm

/-- A morphism acts on the maps out of an object by composition. -/
theorem underlying_mapsOutFunctor_app {S T : C} (g : S ⟶ T) {d : SimplexCategoryᵒᵖ}
    (x : (sHom V S).obj d) :
    ((underlying (mapsOutFunctor V)).map g).hom.app d x = sComp x (constSimplex g d) := by
  refine Eq.trans ?_ (congrArg (sComp x) ((sHom S T).map_id_apply d (constSimplex g d)))
  exact (congrArg (fun w : (sHom (sHom V S) (sHom V T)).obj d => w.app d (𝟙 d) x)
    (enrichedFunctor_constSimplex (mapsOutFunctor V) g d)).symm

variable {Z : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y}

/-- The identity, as a point of the maps out of an object. -/
def mapsOutPoint (Z : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y) :
    Z ⟶ (mapsOutFunctor V).obj V :=
  ObjectProperty.homMk
    { app := fun d => ↾fun _ => sId V d
      naturality := fun d d' θ => by
        ext z
        exact ((congrArg ((sHom V V).map θ) (constSimplex_id V d).symm).trans
          ((map_constSimplex (𝟙 V) θ).trans (constSimplex_id V d'))).symm }

/-- The value of the identity followed by a simplex of maps is the simplex. -/
theorem pointValue_mapsOutPoint [∀ c, Unique (Z.obj.obj c)] {S : C} {d : SimplexCategoryᵒᵖ}
    (f : (sHom V S).obj d) :
    SSet.pointValue (Z := Z.obj) (X := sHom V S)
      (sComp (constSimplex (mapsOutPoint V Z) d) (((mapsOutFunctor V).map V S).app d f)) = f :=
  by
  show sComp (sId V d) ((sHom V S).map (𝟙 d ≫ 𝟙 d) f) = f
  rw [Category.id_comp, (sHom V S).map_id_apply d f, sId_comp]

end CoherentNerve
