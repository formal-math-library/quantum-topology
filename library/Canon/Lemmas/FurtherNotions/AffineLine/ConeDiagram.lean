import Canon.InfinityCat.NerveHomotopy
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Transformations to a constant functor, as diagrams

A transformation from a functor on `A` to a constant one is a functor on `A` with a new terminal
object.  The transformation itself comes back along the map from `Fin 2 × A` that collapses the end.

## Main definitions and results

* `FurtherNotions.collapse A`: the map that collapses the end of the interval.
* `FurtherNotions.coneDiagram τ`: the diagram of a transformation.
* `FurtherNotions.collapse_coneDiagram`: the transformation comes back.
-/

universe v u

open CategoryTheory InfinityCat

noncomputable section

namespace FurtherNotions

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]

variable (A) in
/-- The morphisms to the new terminal object. -/
def toStar : WithTerminal.incl ⟶ (Functor.const A).obj WithTerminal.star where
  app _ := WithTerminal.starTerminal.from _
  naturality _ _ _ := WithTerminal.starTerminal.hom_ext _ _

variable (A) in
/-- The product with an interval, with its end made one object. -/
def collapse : Fin 2 × A ⥤ WithTerminal A :=
  transformationFunctor (toStar A)

/-- A transformation to a constant functor, as a diagram with a new last object. -/
def coneDiagram {P : A ⥤ B} {Z : B} (τ : P ⟶ (Functor.const A).obj Z) : WithTerminal A ⥤ B :=
  WithTerminal.lift P τ.app fun _ _ f => (τ.naturality f).trans (Category.comp_id _)

/-- The diagram with a new last object gives the transformation. -/
theorem collapse_coneDiagram {P : A ⥤ B} {Z : B} (τ : P ⟶ (Functor.const A).obj Z) :
    collapse A ⋙ coneDiagram τ = transformationFunctor τ := by
  have hid : ∀ {X Y : B} (f : X ⟶ Y), f = 𝟙 X ≫ f ≫ 𝟙 Y := fun f =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · exact match x with
    | (0, _) => rfl
    | (1, _) => rfl
  · exact match x, y, f with
    | (0, a), (0, a'), (h, f) => by
      refine Eq.trans ?_ (hid _)
      exact ((coneDiagram τ).map_comp (𝟙 (WithTerminal.of a)) (WithTerminal.incl.map f)).trans
        (congrArg (· ≫ P.map f) (P.map_id a))
    | (0, a), (1, a'), (h, f) => by
      refine Eq.trans ?_ (hid _)
      exact (Category.comp_id (τ.app a)).symm
    | (1, _), (0, _), (h, _) => absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
    | (1, a), (1, a'), (h, f) => by
      refine Eq.trans ?_ (hid _)
      exact (Category.comp_id _).symm

end FurtherNotions
