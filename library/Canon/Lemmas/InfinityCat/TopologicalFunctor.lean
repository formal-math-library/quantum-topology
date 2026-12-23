/-
Continuous functors of topological categories on coherent nerves.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve

/-!
# Continuous functors of topological categories

A functor between topological categories that is continuous on the spaces of morphisms is a
simplicial functor of the singular complexes of these spaces.

## Main definitions and results

* `InfinityCat.OperadicNerve.Objects.functor`: the simplicial functor.
* `InfinityCat.OperadicNerve.Objects.simplexMap_functor`: its values on simplices.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory

noncomputable section

namespace InfinityCat.OperadicNerve.Objects

variable {C D : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  [Category.{u} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (F : Objects hC ⥤ Objects hD)
  (hF : ∀ X Y : Objects hC, Continuous fun f : X ⟶ Y => F.map f)

/-- A functor that is continuous on the spaces of morphisms, as a simplicial functor. -/
def functor : EnrichedFunctor SSet.{u} (Objects hC) (Objects hD) where
  obj := F.obj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨fun f : X ⟶ Y => F.map f, hF X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact F.map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact F.map_comp p.1 p.2

/-- The simplicial functor applies the functor to the morphisms of a simplex. -/
theorem simplexMap_functor {X Y : Objects hC} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (((functor F hF).map X Y).app d x) t = F.map (simplexMap x t) :=
  rfl

end InfinityCat.OperadicNerve.Objects
