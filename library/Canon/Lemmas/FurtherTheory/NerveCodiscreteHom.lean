import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# Maps into the nerve of a codiscrete category

A function on the vertices of a simplicial set gives a map into the nerve of the codiscrete
category on its values, with these values on vertices.

## Main definitions and results

* `FurtherTheory.toNerveCodiscrete`: the map with given values on vertices.
* `FurtherTheory.nerveEquiv_toNerveCodiscrete`: its values.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace FurtherTheory

variable {A : Type u} {X : SSet.{u}}

/-- The map to the nerve of the codiscrete category on `A` with given values on vertices. -/
def toNerveCodiscrete (φ : X _⦋0⦌ → A) : X ⟶ nerve (Codiscrete A) where
  app n := ↾fun x => Codiscrete.functor fun i =>
    φ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CategoryTheory.Functor.ext (fun j => Codiscrete.ext ?_) fun _ _ _ => rfl
    change φ (X.map _ (X.map θ x)) = φ (X.map _ x)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun t => φ (X.map t x))
      (Quiver.Hom.unop_inj (SimplexCategory.const_comp _ θ.unop _))

/-- The value on a vertex. -/
@[simp]
theorem nerveEquiv_toNerveCodiscrete (φ : X _⦋0⦌ → A) (x : X _⦋0⦌) :
    (nerveEquiv ((toNerveCodiscrete φ).app _ x)).as = φ x := by
  change φ (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = φ x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

end FurtherTheory
