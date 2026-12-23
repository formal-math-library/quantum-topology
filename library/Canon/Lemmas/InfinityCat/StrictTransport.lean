import Canon.InfinityCat.FibrewisePaths
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.TransportRelation

/-!
# Transports along strict diagrams

For a map `Θ : nerve D ⟶ B`, natural transformations of functors `J ⥤ D` are homotopies of the
base, and strict composites are triangles, so transports compose along them.

## Main results

* `SSet.TransportsTo.nerve_comp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

namespace SSet.TransportsTo

variable {J D : Type u} [SmallCategory J] [SmallCategory D] {B Y : SSet.{u}} {q : Y ⟶ B}
  (hq : leftFibrations q) (Θ : nerve D ⟶ B) {F G H : J ⥤ D} (α : F ⟶ G) (β : G ⟶ H)
  {z z₁ z₂ : nerve J ⟶ Y}

include hq

/-- Transports compose along strict composites. -/
theorem nerve_comp (h₁ : TransportsTo q (InfinityCat.nerveHomotopy α ≫ Θ) z z₁)
    (h₂ : TransportsTo q (InfinityCat.nerveHomotopy β ≫ Θ) z₁ z₂) :
    TransportsTo q (InfinityCat.nerveHomotopy (α ≫ β) ≫ Θ) z z₂ := by
  rw [← InfinityCat.δ_two_nervePrism α β, Category.assoc] at h₁
  rw [← InfinityCat.δ_zero_nervePrism α β, Category.assoc] at h₂
  rw [← InfinityCat.δ_one_nervePrism α β, Category.assoc]
  exact TransportsTo.comp hq _ h₁ h₂

end SSet.TransportsTo
