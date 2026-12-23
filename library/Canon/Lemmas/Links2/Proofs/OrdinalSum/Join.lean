import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.JoinRestrict
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# The join of two simplices is the ordinal sum

The proofs use the join of two objects `a` and `b` of the simplex category, in which `b` comes
first, with the inclusions of `b` and of `a`.  It is the ordinal sum of Mathlib, the tensor product
of the augmented simplex category, of `b` and `a` in this order.

## Main results

* `Published2.Links.OrdinalSum.join_eq_tensorObjOf`: the objects.
* `Published2.Links.OrdinalSum.inLeft_eq_inl'`, `Published2.Links.OrdinalSum.inRight_eq_inr'`: the
  inclusions of the initial and of the final segment.
* `Published2.Links.OrdinalSum.joinMap_eq_tensorHomOf`: the join of two maps.
-/

open CategoryTheory AugmentedSimplexCategory FusionFieldTheory

namespace Published2.Links.OrdinalSum

variable (a b : SimplexCategory)

/-- The join of the proofs is the ordinal sum, with the second simplex first. -/
theorem join_eq_tensorObjOf : Codiagonal.join a b = tensorObjOf b a := rfl

/-- The second simplex is the initial segment of the join. -/
theorem inLeft_eq_inl' : Codiagonal.inLeft a b = inl' b a := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  rw [inl'_eval]
  rfl

/-- The first simplex is the final segment of the join. -/
theorem inRight_eq_inr' : Codiagonal.inRight a b = inr' b a := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  rw [inr'_eval]
  rfl

/-- The join of two maps is their ordinal sum. -/
theorem joinMap_eq_tensorHomOf {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    Codiagonal.joinMap f g = tensorHomOf g f := by
  refine Codiagonal.join_hom_ext ?_ ?_
  · rw [Codiagonal.inRight_joinMap, inRight_eq_inr', inRight_eq_inr']
    exact (inr_comp_tensorHom (x₁ := .of b) (x₂ := .of a) (y₁ := .of b') (y₂ := .of a') g f).symm
  · rw [Codiagonal.inLeft_joinMap, inLeft_eq_inl', inLeft_eq_inl']
    exact (inl_comp_tensorHom (x₁ := .of b) (x₂ := .of a) (y₁ := .of b') (y₂ := .of a') g f).symm

end Published2.Links.OrdinalSum
