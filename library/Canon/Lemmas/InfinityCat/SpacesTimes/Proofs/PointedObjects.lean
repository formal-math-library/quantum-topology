import Canon.Lemmas.InfinityCat.Proofs.PointedObjectsInitial
import Canon.Lemmas.InfinityCat.SpacesTimes.EmptyFamily

/-!
# Pointed spaces under product

The families of spaces with a point of their product are the pointed objects of spaces with their
products.

## Main results

* `InfinityCat.SpacesTimes.isPointedObjects_memberProduct`
-/

universe u

open CategoryTheory InfinityFoundations

namespace InfinityCat

/-- **Pointed spaces under product are the pointed objects of spaces under product.** -/
theorem SpacesTimes.isPointedObjects_memberProduct :
    IsPointedObjects proj.{u} (classifiedFibration.proj memberProduct ≫ proj)
      (classifiedFibration.proj memberProduct) := by
  obtain ⟨v, hv, hi⟩ := exists_isStronglyInitial_memberProduct.{u}
  refine isPointedObjects_of_isStronglyInitial
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj _) hi ?_
  rw [hv]
  exact ComposableArrows.ext₀ rfl

end InfinityCat
