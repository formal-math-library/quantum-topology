/-
Monoidal functors from a group to the categorical group with one object.
-/
import Canon.Lemmas.CategoricalGroup.MonoidGraded
import Canon.Lemmas.CategoricalGroup.Obstruction

/-!
# The monoidal functor of a 2-cocycle

A 2-cocycle of a group `G`, with values in an abelian group `A` on which `G` acts trivially, is the
tensorator of a monoidal functor from `G` to the categorical group with one object and the
automorphisms `A`.

* `FurtherTheory.FourthInvariant.cocycleFunctor`: that functor.
-/

namespace FurtherTheory.FourthInvariant

open CategoryTheory IsCategoricalGroup TensorCat DeltaCategory

universe u w

variable {G : Type u} [Group G] {A : Type w} [CommGroup A] (ω : G × G → A)
  (hω : ∀ g h k, ω (h, k) * ω (g, h * k) = ω (g, h) * ω (g * h, k))

/-- The monoidal functor to the categorical group with one object whose tensorators are a
2-cocycle. -/
noncomputable def cocycleFunctor : MonoidalFunctor (Discrete G) (DeltaCategory PUnit.{1} A) :=
  monoidalFunctorOf (x := fun _ => of PUnit.unit) (fun g h => isoOfEq rfl (ω (g, h)))
    fun g h k => discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * k = h * k)
      (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm (hom_ext (by
        simp only [compTo, eqToHom_refl, Category.comp_id, unitAct_one, scalar_comp, one_mul,
          scalar_associator_hom, scalar_whiskerLeft, scalar_whiskerRight, scalar_isoOfEq_hom]
        exact hω g h k))

end FurtherTheory.FourthInvariant
