import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityTwo.CoreOfShapes

/-!
# Powers of simplicial objects in simplicial sets

The maps from `K` to the simplicial object of the maps from `A` to the levels of `H` are the maps
from `A` to the simplicial set of the maps from `K` to `H`. So the powers of a Reedy fibrant object
are Reedy fibrant.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.powerIso`, `AdditionalLemmas.InfinityTwo.resPowerIso`
* `AdditionalLemmas.InfinityTwo.IsReedyFibrant.power`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}} {K L : SSet.{u}}

/-- The maps to the powers are the power of the maps. -/
def powerIso (H : SimplicialObject SSet.{u}) (K A : SSet.{u}) :
    shapeSpace K (H ⋙ ihom A) ≅ (ihom A).obj (shapeSpace K H) :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := fun s =>
        { app := fun d f => ↾fun a =>
            { app := fun c => ↾fun x =>
                (shapeSpace.value s x : A.HomObj (H.obj c) (coyoneda.obj (op q))).app d f a
              naturality := fun c c' θ => by
                ext x
                exact congrArg (fun t : A.HomObj (H.obj c') (coyoneda.obj (op q)) => t.app d f a)
                  (NatTrans.naturality_apply (s : K ⟶ (H ⋙ ihom A).flip.obj q) θ x) }
          naturality := fun {d e} g f => by
            ext a
            refine shapeSpace.hom_ext fun c x => ?_
            exact congrArg (fun t => t a)
              ((shapeSpace.value s x : A.HomObj (H.obj c) (coyoneda.obj (op q))).naturality g f) }
      invFun := fun t =>
        { app := fun c => ↾fun x =>
            { app := fun d f => ↾fun a => shapeSpace.value
                ((t : A.HomObj (shapeSpace K H) (coyoneda.obj (op q))).app d f a) x
              naturality := fun {d e} g f => by
                ext a
                exact congrArg (fun r => shapeSpace.value (r a : (shapeSpace K H).obj e) x)
                  ((t : A.HomObj (shapeSpace K H) (coyoneda.obj (op q))).naturality g f) }
          naturality := fun c c' θ => by
            ext x
            refine Functor.HomObj.ext (funext fun d => funext fun f => ?_)
            ext a
            exact NatTrans.naturality_apply ((t : A.HomObj (shapeSpace K H)
              (coyoneda.obj (op q))).app d f a : K ⟶ H.flip.obj d) θ x }
      left_inv := fun s => rfl
      right_inv := fun t => rfl }) fun θ => rfl

/-- Restriction of the maps to the powers is the power of the restriction. -/
def resPowerIso (i : K ⟶ L) (H : SimplicialObject SSet.{u}) (A : SSet.{u}) :
    Arrow.mk (shapeSpace.res i (H ⋙ ihom A)) ≅ Arrow.mk ((ihom A).map (shapeSpace.res i H)) :=
  Arrow.isoMk (powerIso H L A) (powerIso H K A) rfl

/-- The powers of a Reedy fibrant object are Reedy fibrant. -/
theorem IsReedyFibrant.power (hH : IsReedyFibrant H) (A : SSet.{u}) :
    IsReedyFibrant (H ⋙ ihom A) := by
  refine isReedyFibrant_iff.2 fun {K L} _ _ i _ j _ hj => ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_right j (resPowerIso i H A)).2
    (hj.hasLiftingProperty ((hH.isIsofibration i).ihom_map A))

end AdditionalLemmas.InfinityTwo
