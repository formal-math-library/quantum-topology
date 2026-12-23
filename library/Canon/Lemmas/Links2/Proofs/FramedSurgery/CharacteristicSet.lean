/-
The characteristic sets used with handle slides are the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Characteristic
import Canon.Published2.CharacteristicSet

/-!
# Characteristic sets of an integer matrix, modulo two and in the field with two elements

The proofs about handle slides say that a set of indices is characteristic by an equation in the
field with two elements, the official notion by a congruence of integers.  The two agree for every
square integer matrix.

## Main statement

* `Published2.Links.FramedSurgery.isCharacteristicSet_iff`.
-/

namespace Published2.Links.FramedSurgery

/-- For every square integer matrix, the finite sets of indices which are characteristic in the
sense of the proofs about handle slides are exactly the characteristic sets of the official
notion. -/
theorem isCharacteristicSet_iff {n : Type*} (A : Matrix n n ℤ) (C : Finset n) :
    Canon.IsCharacteristicSet A C ↔ Published2.IsCharacteristicSet A C := by
  refine forall_congr' fun i => ?_
  rw [← Int.cast_sum]
  exact ZMod.intCast_eq_intCast_iff _ _ 2

end Published2.Links.FramedSurgery
