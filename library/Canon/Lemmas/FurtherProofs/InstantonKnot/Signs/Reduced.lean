/-
Signs of operators which reduce to operators on a smaller space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered

/-!
# Reduced operators

Let `T` be an operator from `E` to `F`, for example a linearised equation on a manifold, and let `κ`
and `π` connect these spaces with smaller ones, for example with the normal fields of a surface near
which `T` has small values.  If the equations `T x + κ s = f`, `π x = η` have unique solutions, then
`T` reduces to the operator `A` with `s = -A η` for `f = 0`.  Further unknowns and equations for `A`
are lifted to such for `T`.

## Main definitions

* `FurtherProofs.InstantonKnot.coupled κ π T`: the operator of the pair of equations.
* `FurtherProofs.InstantonKnot.ReducesTo κ π T A`: the operator `T` reduces to `A`.
* `FurtherProofs.InstantonKnot.lifted κ π T S`: the operator `T` with the unknowns and equations
  of `S`.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The operator `T` with the further unknowns `κ` and the further equations `π`. -/
def coupled (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) : E × F' →L[ℝ] F × E' :=
  (T.coprod κ).prod (π ∘L .fst ℝ E F')

@[simp]
theorem coupled_apply (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (x : E × F') :
    coupled κ π T x = (T x.1 + κ x.2, π x.1) := rfl

/-- The operator `T` *reduces* to `A`: the equations `T x + κ s = f` and `π x = η` have unique
solutions, and `s = -A η` if `f = 0`. -/
structure ReducesTo (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (A : E' →L[ℝ] F') : Prop where
  isInvertible : (coupled κ π T).IsInvertible
  apply_eq {x : E} {s : F'} : T x + κ s = 0 → A (π x) = -s

/-- The operator `T` with the unknowns and equations of an operator between the smaller spaces. -/
def lifted (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (S : E' × U →L[ℝ] F' × W) :
    E × U →L[ℝ] F × W :=
  (T.coprod (κ ∘L .fst ℝ F' W ∘L S ∘L .inr ℝ E' U)).prod
    (.snd ℝ F' W ∘L S ∘L π.prodMap (.id ℝ U))

@[simp]
theorem lifted_apply (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (S : E' × U →L[ℝ] F' × W)
    (x : E × U) : lifted κ π T S x = (T x.1 + κ (S (0, x.2)).1, (S (π x.1, x.2)).2) := rfl

@[simp]
theorem corner_lifted (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F)
    (S : E' × U →L[ℝ] F' × W) : corner (lifted κ π T S) = T := by
  ext x
  simp [← Prod.zero_eq_mk]

end FurtherProofs.InstantonKnot
