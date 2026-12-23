/-
Groups in which two elements commute or generate a free group.
-/
import Canon.Lemmas.Links2.GroupTheory.FreePairs
import Canon.Lemmas.Port.GroupTheory.CyclicPairs

/-!
# Groups in which two elements commute or generate a free group

The proofs about surface groups have their own name for this property. They use it together with
torsion-freeness.

## Main result

* `Published2.Links.noncommutingPairsFree_iff`
-/

namespace Published2.Links

/-- In a torsion-free group two elements that do not commute are always a basis of a free subgroup
if and only if all subgroups with two generators are free abelian or free. -/
theorem noncommutingPairsFree_iff (G : Type*) [Group G] [h : IsMulTorsionFree G] :
    Port.NoncommutingPairsFree G ↔ HasFreePairs G :=
  (hasFreePairs_iff.trans (and_iff_right h)).symm

end Published2.Links
