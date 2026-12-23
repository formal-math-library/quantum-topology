import Canon.Lemmas.InfinityCat.LocalAlongTransformation
import Canon.Lemmas.InfinityCat.LocalOver

/-!
# Locality over the base, up to natural equivalence

Over a quasicategory, locality of a left fibration along a map does not see a natural equivalence
of the structure map.

## Main results

* `SSet.IsLocalOver.iff_of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace SSet.IsLocalOver

/-- Locality does not change along a natural equivalence of the structure map. -/
theorem iff_of_areNaturallyEquivalent {B X Y : SSet.{u}} [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) (f : X ⟶ Y) {w w' : Y ⟶ B}
    (h : AreNaturallyEquivalent w w') : IsLocalOver W f w ↔ IsLocalOver W f w' := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  exact isLocalAlong_iff_of_isInvertibleTransformation hW f H hH

end SSet.IsLocalOver
