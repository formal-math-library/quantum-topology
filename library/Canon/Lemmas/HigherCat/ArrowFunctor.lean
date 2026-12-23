import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# A natural transformation as a diagram on the product with the arrow

A natural transformation `η : A ⟶ B` of functors `D ⥤ E` is the same as a functor
`Fin 2 × D ⥤ E`: on `0 × D` it is `A`, on `1 × D` it is `B`, and the arrow `0 ⟶ 1` acts by `η`.

## Main definitions and results

* `HigherCat.arrowFunctor η`, `HigherCat.arrowFunctor.homMk`: the functor and the maps of it
  given by commutative squares.
* `HigherCat.prod_comp_arrowFunctor`, `HigherCat.arrowFunctor_comp`: the functor of a whiskered
  transformation.
-/

open CategoryTheory

universe v v' u u'

namespace HigherCat

variable {D D' : Type} [SmallCategory D] [SmallCategory D'] {E : Type u} [Category.{v} E]
  {A B A' B' : D ⥤ E}

/-- The functor on `Fin 2 × D` given by a natural transformation: it is the source on `0 × D`
and the target on `1 × D`. -/
def arrowFunctor (η : A ⟶ B) : Fin 2 × D ⥤ E :=
  Functor.uncurry.obj (ComposableArrows.mk₁ η)

/-- The map of arrow functors given by a commutative square of natural transformations. -/
def arrowFunctor.homMk {η : A ⟶ B} {η' : A' ⟶ B'} (f : A ⟶ A') (g : B ⟶ B')
    (w : η ≫ g = f ≫ η') : arrowFunctor η ⟶ arrowFunctor η' :=
  Functor.uncurry.map (ComposableArrows.homMk₁ f g w)

/-- Arrow functors of transformations with equal ends that agree are equal. -/
theorem arrowFunctor.ext {η : A ⟶ B} {η' : A' ⟶ B'} (hA : A = A') (hB : B = B')
    (w : η = eqToHom hA ≫ η' ≫ eqToHom hB.symm) : arrowFunctor η = arrowFunctor η' :=
  congrArg Functor.uncurry.obj (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ η)
    (G := ComposableArrows.mk₁ η') hA hB w)

/-- Restricting the functor of a transformation along a functor of the second factor gives the
functor of the restricted transformation. -/
theorem prod_comp_arrowFunctor (Φ : D' ⥤ D) (η : A ⟶ B) :
    (𝟭 (Fin 2)).prod Φ ⋙ arrowFunctor η = arrowFunctor (Functor.whiskerLeft Φ η) := by
  refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f => ?_
  · obtain ⟨i, d⟩ := X
    fin_cases i <;> rfl
  · obtain ⟨i, d⟩ := X
    obtain ⟨j, d'⟩ := Y
    obtain ⟨f, g⟩ := f
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · rfl

/-- Composing the functor of a transformation with a functor gives the functor of the composed
transformation. -/
theorem arrowFunctor_comp {E' : Type u'} [Category.{v'} E'] (η : A ⟶ B) (G : E ⥤ E') :
    arrowFunctor η ⋙ G = arrowFunctor (Functor.whiskerRight η G) := by
  refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f => ?_
  · obtain ⟨i, d⟩ := X
    fin_cases i <;> rfl
  · obtain ⟨i, d⟩ := X
    obtain ⟨j, d'⟩ := Y
    obtain ⟨f, g⟩ := f
    fin_cases i <;> fin_cases j
    · exact heq_of_eq ((G.map_comp _ _).trans (congrArg (· ≫ G.map _) (G.map_id _)))
    · exact heq_of_eq ((G.map_comp _ _).trans rfl)
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · exact heq_of_eq ((G.map_comp _ _).trans (congrArg (· ≫ G.map _) (G.map_id _)))

end HigherCat
