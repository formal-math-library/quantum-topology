import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Simplices
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# The size of the category of simplices

The category of simplices of a superspace is locally small, and small if the superspace is.
-/

universe u t

open CategoryTheory Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

instance (m n : SignedSimplex) : Finite (m ⟶ n : Type t) :=
  have : Finite Parity.{t} := inferInstanceAs (Finite (ULift (ZMod 2)))
  inferInstanceAs (Finite ((Fin (m.of.len + 1) → Parity.{t}) × (m.of ⟶ n.of)))

variable (X : (ActionSimplex BZTwo.{t}.X)ᵒᵖ ⥤ Type t)

theorem small_simplices (h : ∀ n, Small.{u} (X.obj n)) : Small.{u} (Simplices X) :=
  have (n : SignedSimplexᵒᵖ) : Small.{u} ((SignedSimplex.toAction.op ⋙ X).obj n) := h _
  small_sigma _

instance : LocallySmall.{u} (Simplices X) where
  hom_small x y := small_of_injective (β := y.1.unop ⟶ x.1.unop) (f := fun g => g.1.unop)
    fun _ _ h => Subtype.ext (Quiver.Hom.unop_inj h)

end FurtherProofs.MultifusionClassification
