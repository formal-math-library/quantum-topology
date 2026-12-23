import Canon.Lemmas.InfinityCat.Cylinder
import Mathlib.CategoryTheory.Category.ULift

/-!
# Natural transformations of functors to a category with smaller sets of morphisms

A functor from a category whose morphisms are lifted to a larger universe has a map of nerves as
well, and a natural transformation of such functors gives a homotopy of these maps.

## Main definitions

* `InfinityCat.nerveMapLift`: the map of nerves of a functor.
* `InfinityCat.nerveHomotopyLift`: the homotopy of a natural transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J D : Type u} [Category.{u} J] [Category.{0} D]

/-- The map of nerves of a functor to a category with smaller sets of morphisms. -/
def nerveMapLift (F : J ⥤ D) : nerve J ⟶ nerve D where
  app _ := ↾fun X => (F.mapComposableArrows _).obj X

/-- The map of nerves of a constant functor is constant. -/
theorem nerveMapLift_const (X : D) :
    nerveMapLift ((Functor.const J).obj X) = SSet.const (nerveEquiv.symm X) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Functor.hext (fun _ => rfl)
    fun _ _ _ => HEq.rfl

/-- The map of nerves that forgets a lift of the morphisms. -/
def nerveDown : nerve (ULiftHom.{u} D) ⟶ nerve D where
  app _ := ↾fun X => (ULiftHom.down.mapComposableArrows _).obj X

variable {F F' : J ⥤ D} (α : F ⟶ F')

/-- The homotopy of a natural transformation. -/
def nerveHomotopyLift : nerve J ⊗ Δ[1] ⟶ nerve D :=
  nerveHomotopy (Functor.whiskerRight α (ULiftHom.up : D ⥤ ULiftHom.{u} D)) ≫ nerveDown

/-- The homotopy starts at the first functor. -/
theorem ι₀_nerveHomotopyLift : ι₀ ≫ nerveHomotopyLift α = nerveMapLift F :=
  congrArg (· ≫ nerveDown)
    (ι₀_nerveHomotopy (Functor.whiskerRight α (ULiftHom.up : D ⥤ ULiftHom.{u} D)))

/-- The homotopy ends at the second functor. -/
theorem ι₁_nerveHomotopyLift : ι₁ ≫ nerveHomotopyLift α = nerveMapLift F' :=
  congrArg (· ≫ nerveDown)
    (ι₁_nerveHomotopy (Functor.whiskerRight α (ULiftHom.up : D ⥤ ULiftHom.{u} D)))

/-- The edges of the homotopy are the components of the natural transformation. -/
theorem component_nerveHomotopyLift (X : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ nerveHomotopyLift α) =
      ComposableArrows.mk₁ (α.app X) :=
  (component_comp _ _ _).trans ((congrArg (fun e => nerveDown.app (op ⦋1⦌) e)
    (component_nerveHomotopy _ X)).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id (α.app X))).symm))

end InfinityCat
