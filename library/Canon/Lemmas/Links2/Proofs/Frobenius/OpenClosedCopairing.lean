import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.Frobenius.OpenClosed.Identities

/-!
# The copairing of a Frobenius object

The copairing of the state sum of open-closed surfaces is the official pair of outgoing ribbons, for
every Frobenius object of every monoidal category.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published2.Links.Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For every Frobenius object `A` the copairing `𝟙 ⟶ A ⊗ A` of the open-closed state sum is the
official morphism `Δ ∘ η`. -/
theorem openClosedCopairing_eq (A : C) [FrobeniusObj A] :
    OpenClosedTFT.StateSum.copairing A = DefectTQFT.FRS.pairMorphism A :=
  rfl

end Published2.Links.Frobenius
