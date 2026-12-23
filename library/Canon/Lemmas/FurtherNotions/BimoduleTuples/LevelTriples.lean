import Canon.Lemmas.FurtherNotions.BimoduleTuples.Levels

/-!
# Two transformations as one functor on indices with two levels

For transformations `α : F₀ ⟶ F₁` and `β : F₁ ⟶ F₂` of functors on `J` there is one functor on the
indices with two levels that is `α` on one edge of the square of levels and `α ≫ β` on the diagonal.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.toLast α β`: the transformation from `α` to the constant levels.
* `FurtherNotions.BimoduleTuples.diagonal_levels`: the functor on the diagonal.
-/

universe v' w' v w

open CategoryTheory

namespace FurtherNotions.BimoduleTuples

variable {J : Type w} [Category.{v} J] {C : Type w'} [Category.{v'} C] {F₀ F₁ F₂ : J ⥤ C}
  (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂)

/-- The transformation from the levels of `α` to the target of `β` on both levels. -/
def toLast : levels α ⟶ CategoryTheory.Prod.fst J (Fin 2) ⋙ F₂ where
  app
    | (j, 0) => α.app j ≫ β.app j
    | (j, 1) => β.app j
  naturality := fun (i, a) (j, b) f => by
    match a, b, f with
    | 0, 0, f => exact (α ≫ β).naturality f.1
    | 0, 1, f => exact (Category.assoc _ _ _).trans ((α ≫ β).naturality f.1)
    | 1, 1, f => exact β.naturality f.1
    | 1, 0, f => exact (not_down f).elim

/-- The diagonal of the square of levels. -/
abbrev diagonal (J : Type w) [Category.{v} J] : J × Fin 2 ⥤ (J × Fin 2) × Fin 2 :=
  Functor.prod' (𝟭 _) (CategoryTheory.Prod.snd J (Fin 2))

/-- **On the diagonal** there is the composite transformation. -/
theorem diagonal_levels : diagonal J ⋙ levels (toLast α β) = levels (α ≫ β) := by
  refine Functor.hext (fun ⟨j, a⟩ => ?_) fun ⟨i, a⟩ ⟨j, b⟩ f => ?_
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a, b, f with
    | 0, 0, f => rfl
    | 0, 1, f => exact heq_of_eq (Category.assoc _ _ _)
    | 1, 1, f => rfl
    | 1, 0, f => exact (not_down f).elim

end FurtherNotions.BimoduleTuples
