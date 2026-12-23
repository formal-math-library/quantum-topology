/-
Functors that are inverse up to zigzags of natural transformations are weak equivalences of nerves.
-/
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.IsConnected

/-!
# Zigzags of natural transformations and nerves

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag`: functors that
  are inverse up to zigzags of natural transformations are weak equivalences of nerves.
-/

universe v u

open CategoryTheory HigherCat

namespace FurtherProofs.MultifusionClassification

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- A zigzag of natural transformations gives homotopic maps of nerves. -/
theorem homotopyClass_nerveMap_eq_of_zigzag {F G : C ⥤ D} (h : Zigzag F G) :
    HomotopyClass.mk (nerveMap F) = HomotopyClass.mk (nerveMap G) := by
  induction h with
  | refl => rfl
  | tail _ h' ih =>
    refine ih.trans ?_
    rcases h' with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
    · exact homotopyClass_nerveMap_eq α
    · exact (homotopyClass_nerveMap_eq α).symm

/-- Functors that are inverse up to zigzags of natural transformations are weak equivalences of
nerves. -/
theorem isWeakEquivalence_nerveMap_of_zigzag (F : C ⥤ D) (G : D ⥤ C) (h : Zigzag (F ⋙ G) (𝟭 C))
    (h' : Zigzag (G ⋙ F) (𝟭 D)) : IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap F) (nerveMap G)
    (homotopyClass_nerveMap_eq_of_zigzag h) (homotopyClass_nerveMap_eq_of_zigzag h')

end FurtherProofs.MultifusionClassification
