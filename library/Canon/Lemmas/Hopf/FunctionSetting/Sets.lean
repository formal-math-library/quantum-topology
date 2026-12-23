/-
Sets with all maps as a setting for function algebras: the functor of all functions with values
in a commutative ring, and a group as a group object of the category of sets.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp

/-!
# All functions on sets

For a commutative ring `k`, every set `X` has the algebra `Map (X, k)` of all maps from `X` to
`k`, with the pointwise operations, and a map of sets pulls functions back. The category of sets
has finite products, the functions on a one-point set are the constants, and a group is a group
object of this category.

* `Hopf.mapFunctor k`: the functor `X ↦ Map (X, k)` from the opposite of the category of sets to
  commutative `k`-algebras.
* `Hopf.bijective_algebraMap_mapFunctor k`: the functions on the one-point set are `k`.
* `Hopf.typeGrp G`: a group `G` as a group object of the category of sets.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe u

namespace Hopf

/-- The functor of all functions: a set `X` goes to the algebra `Map (X, k)` of all maps from `X`
to the commutative ring `k`, with the pointwise operations, and a map `f : X → Y` to the pullback
`ψ ↦ ψ ∘ f`. -/
@[reducible] noncomputable def mapFunctor (k : Type u) [CommRing k] :
    (Type u)ᵒᵖ ⥤ CommAlgCat.{u} k where
  obj X := CommAlgCat.of k (X.unop → k)
  map f := CommAlgCat.ofHom
    { toFun := fun ψ x => ψ (f.unop x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functions on a one-point set are the constants: the structure map from `k` to the
functions on the terminal set is bijective. -/
theorem bijective_algebraMap_mapFunctor (k : Type u) [CommRing k] :
    Function.Bijective (algebraMap k ((mapFunctor k).obj (op (𝟙_ (Type u))))) := by
  refine ⟨fun a b hab => congrFun hab PUnit.unit, fun f => ⟨f PUnit.unit, ?_⟩⟩
  funext x
  cases x
  rfl

/-- A group, as a group object of the category of sets. -/
noncomputable abbrev typeGrp (G : Type u) [Group G] : Grp (Type u) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)

end Hopf
