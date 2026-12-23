import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# A map that identifies parallel maps

Every simplicial set maps to the nerve of the quotient of its homotopy category in which all maps
with the same ends are identified.

## Main definitions and results

* `LanglandsStatement.identifyParallel`: the map.
* `LanglandsStatement.map_identifyParallel_eq`: it takes parallel maps to one map.
-/

noncomputable section

universe u

open CategoryTheory

namespace LanglandsStatement

/-- The relation that identifies all maps with the same ends. -/
def parallel (C : Type u) [SmallCategory C] : HomRel C := fun _ _ _ _ => True

/-- The map of a simplicial set to the nerve of its homotopy category in which all parallel maps are
identified. -/
def identifyParallel (A : SSet.{u}) : A ⟶ nerve (Quotient (parallel (SSet.hoFunctor.obj A))) :=
  nerveAdjunction.homEquiv A (.of _) (Quotient.functor (parallel (SSet.hoFunctor.obj A))).toCatHom

/-- On homotopy categories it is the projection. -/
theorem map_identifyParallel_comp (A : SSet.{u}) :
    (SSet.hoFunctor.map (identifyParallel A)).toFunctor ⋙
      (nerveAdjunction.counit.app (.of (Quotient (parallel (SSet.hoFunctor.obj A))))).toFunctor =
        Quotient.functor (parallel (SSet.hoFunctor.obj A)) :=
  congrArg Cat.Hom.toFunctor
    ((nerveAdjunction.homEquiv_counit A (.of _) (identifyParallel A)).symm.trans
      (Equiv.symm_apply_apply _ _))

/-- The homotopy category of a nerve is the category. -/
theorem faithful_counit (C : Cat.{u, u}) : (nerveAdjunction.counit.app C).toFunctor.Faithful :=
  (Cat.equivOfIso (asIso (nerveAdjunction.counit.app C))).faithful_functor

/-- It takes parallel maps to one map. -/
theorem map_identifyParallel_eq (A : SSet.{u}) {x y : SSet.hoFunctor.obj A} (f g : x ⟶ y) :
    (SSet.hoFunctor.map (identifyParallel A)).toFunctor.map f =
      (SSet.hoFunctor.map (identifyParallel A)).toFunctor.map g := by
  have := faithful_counit (.of (Quotient (parallel (SSet.hoFunctor.obj A))))
  apply (nerveAdjunction.counit.app
      (.of (Quotient (parallel (SSet.hoFunctor.obj A))))).toFunctor.map_injective
  have h := fun f : x ⟶ y => Functor.congr_hom (map_identifyParallel_comp A) f
  refine (h f).trans (Eq.trans ?_ (h g).symm)
  rw [CategoryTheory.Quotient.sound (parallel _) (f₁ := f) (f₂ := g) trivial]

end LanglandsStatement

end
