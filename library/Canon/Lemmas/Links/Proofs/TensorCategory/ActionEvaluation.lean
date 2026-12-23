import Canon.Lemmas.TensorCat.GroupTheoretical.InductionModuleHom
import Canon.Published.TensorCategory.ActionAdjunction

/-!
# The evaluation of a dual object acting on a module category

Let `Y` be a dual of the object `X` of a monoidal category that acts on a category `M`. The
evaluation and the coevaluation, acting on an object `m` of `M`, are
`TensorCat.GroupTheoretical.actEval` and `TensorCat.GroupTheoretical.actCoev`. They are the counit
and the unit at `m` of the adjunction `Published.TensorCategory.actionAdjunction`.

## Main results

* `Published.Links.ActionEvaluation.actEval_eq`: the counit.
* `Published.Links.ActionEvaluation.actCoev_eq`: the unit.
-/

open CategoryTheory MonoidalCategory

namespace Published.Links.ActionEvaluation

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M] (X Y : C) [ExactPairing X Y]

/-- **The acting evaluation.** For each object `m` of a module category the morphism
`TensorCat.GroupTheoretical.actEval X Y m` from `Y ⊙ₗ X ⊙ₗ m` to `m` is equal to the counit at `m`
of the adjunction `Published.TensorCategory.actionAdjunction X Y`. -/
theorem actEval_eq (m : M) : TensorCat.GroupTheoretical.actEval X Y m =
    (Published.TensorCategory.actionAdjunction X Y).counit.app m :=
  rfl

/-- The acting coevaluation `TensorCat.GroupTheoretical.actCoev X Y m` from `m` to `X ⊙ₗ Y ⊙ₗ m` is
equal to the unit at `m` of the adjunction `Published.TensorCategory.actionAdjunction X Y`. -/
theorem actCoev_eq (m : M) : TensorCat.GroupTheoretical.actCoev X Y m =
    (Published.TensorCategory.actionAdjunction X Y).unit.app m :=
  rfl

end Published.Links.ActionEvaluation
