import Canon.Lemmas.FurtherTheory.AnimatedColimits.Colimits
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.ConerveExistence
import Canon.Lemmas.Quasicategory.ProductColimit

/-!
# Čech conerves of animated algebras under the ground ring

Animated algebras have finite coproducts, so every map out of an initial animated algebra, that is
out of the ground ring, has an augmented Čech conerve.

## Main results

* `FurtherTheory.AnimatedColimits.exists_isAugmentedCechConerve`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry

namespace FurtherTheory.AnimatedColimits

/-- **Every map out of an initial animated algebra has an augmented Čech conerve.** -/
theorem exists_isAugmentedCechConerve {k : Type u} [CommRing k] {a b : (animatedAlgebras k) _⦋0⦌}
    (ha : IsStronglyInitial a) (f : SSet.Edge a b) : ∃ X, IsAugmentedCechConerve f X := by
  have := animatedAlgebras.quasicategory k
  exact AugmentedCechNerve.exists_isAugmentedCechConerve f fun n =>
    AugmentedCechNerve.hasColimitsOfShape_altSlice ha
      (hasColimitsOfShape k (SSet.small_nerve_discrete _))

end FurtherTheory.AnimatedColimits
