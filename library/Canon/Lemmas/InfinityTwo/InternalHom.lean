/-
The universal property of the internal hom of simplicial objects in simplicial sets.
-/
import Canon.CategoryTheory.InfinityTwo.Functor.Replacement

/-!
# The universal property of the internal hom

The maps from a simplicial object `X` to the internal hom of `S` and `P` are the maps `S ⊗ X ⟶ P`.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.internalHomEquiv`: the bijection.
* `AdditionalLemmas.InfinityTwo.evaluation`: the evaluation of the internal hom.
* `AdditionalLemmas.InfinityTwo.whiskerLeft_evaluation`: the bijection is composition with the evaluation.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AdditionalLemmas.InfinityTwo

variable (S P : SimplicialObject SSet.{u})

/-- The maps to the internal hom of `S` and `P` are the maps from a product with `S` to `P`. -/
def internalHomEquiv (X : SimplicialObject SSet.{u}) : (S ⊗ X ⟶ P) ≃ (X ⟶ internalHom S P) :=
  (Functor.fullyFaithfulUncurry.homEquiv (X := S ⊗ X) (Y := P)).trans
    (((ihom.adjunction (Functor.uncurry.obj S)).homEquiv (Functor.uncurry.obj X) _).trans
      (Functor.currying.toAdjunction.homEquiv X _))

/-- The bijection is natural in the source. -/
theorem internalHomEquiv_naturality {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) (g : S ⊗ Y ⟶ P) :
    internalHomEquiv S P X (S ◁ f ≫ g) = f ≫ internalHomEquiv S P Y g :=
  (congrArg (Functor.currying.toAdjunction.homEquiv X _)
    ((ihom.adjunction (Functor.uncurry.obj S)).homEquiv_naturality_left (Functor.uncurry.map f)
      (Functor.uncurry.map g))).trans
    (Functor.currying.toAdjunction.homEquiv_naturality_left f _)

/-- The evaluation of the internal hom. -/
def evaluation : S ⊗ internalHom S P ⟶ P :=
  (internalHomEquiv S P _).symm (𝟙 _)

/-- The map of a product with `S` that belongs to a map to the internal hom is its composite with the
evaluation. -/
theorem whiskerLeft_evaluation {X : SimplicialObject SSet.{u}} (f : X ⟶ internalHom S P) :
    S ◁ f ≫ evaluation S P = (internalHomEquiv S P X).symm f := by
  rw [Equiv.eq_symm_apply, internalHomEquiv_naturality, evaluation, Equiv.apply_symm_apply,
    Category.comp_id]

end AdditionalLemmas.InfinityTwo

end
