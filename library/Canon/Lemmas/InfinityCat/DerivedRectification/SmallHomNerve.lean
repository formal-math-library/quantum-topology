import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Mathlib.CategoryTheory.Category.ULift

/-!
# Nerves of functors out of a category with small homs

A functor out of a category whose homs are in the lowest universe gives a map of nerves, and a
natural transformation between two such functors, inverted by a map out of the second nerve, a
natural equivalence after that map.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat.DerivedRectification

variable {C : Type (max u v)} [Category.{0} C] {E : Type (max u v)} [Category.{v} E]

/-- The map of nerves of a functor from a category with small homs. -/
def nerveMapOfSmallHom (F : C ⥤ E) : nerve C ⟶ nerve E where
  app _ := ↾fun s => s ⋙ F
  naturality _ _ _ := rfl

/-- The map to the nerve with lifted homs. -/
def nerveLiftHom : nerve C ⟶ nerve (ULiftHom.{v} C) where
  app _ := ↾fun s => s ⋙ ULiftHom.up
  naturality _ _ _ := rfl

/-- The map of nerves factors through the lift of homs. -/
theorem nerveLiftHom_comp (F : C ⥤ E) :
    nerveLiftHom ≫ nerveMap (ULiftHom.down ⋙ F) = nerveMapOfSmallHom F := rfl

/-- Composing functors composes the maps of nerves. -/
theorem nerveMap_comp_nerveMapOfSmallHom {C' : Type (max u v)} [Category.{0} C'] (G : C' ⥤ C)
    (F : C ⥤ E) : nerveMap G ≫ nerveMapOfSmallHom F = nerveMapOfSmallHom (G ⋙ F) := rfl

/-- A natural transformation with inverted components becomes a natural equivalence. -/
theorem natEquiv_nerveMapOfSmallHom_comp {L : SSet.{max u v}} [Quasicategory L]
    {loc : nerve E ⟶ L} {T : MorphismProperty E}
    (hloc : ∀ e, nerveEdges T e → L.IsInvertibleEdge (loc.app _ e))
    {F G : C ⥤ E} (η : F ⟶ G) (hη : ∀ b, T (η.app b)) :
    NatEquiv (nerveMapOfSmallHom F ≫ loc) (nerveMapOfSmallHom G ≫ loc) := by
  rw [← nerveLiftHom_comp, ← nerveLiftHom_comp, Category.assoc, Category.assoc]
  exact CobordismGeneral.Localisation.natEquiv_comp_left _
    (natEquiv_nerveMap_comp_of_app hloc (Functor.whiskerLeft ULiftHom.down η) fun b => hη _)

end InfinityCat.DerivedRectification
