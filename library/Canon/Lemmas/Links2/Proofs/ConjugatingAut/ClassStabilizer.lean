/-
Two versions of the stabiliser of a family of conjugacy classes.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.ClassStabilizer
import Canon.Published2.GroupTheory.ConjugatingAut

/-!
# The stabiliser of a family of conjugacy classes

The proofs about free groups have their own version of the group of the automorphisms that send each
member of a family to a conjugate.  It is the published one for free groups.

## Main result

* `Published2.Links.ConjugatingAut.classStabilizer_eq`
-/

namespace Published2.Links.ConjugatingAut

/-- The two versions of the stabiliser of the conjugacy classes of a family of elements of a free
group are equal. -/
theorem classStabilizer_eq {α ι : Type*} (U : ι → FreeGroup α) :
    FreeGroup.classStabilizer U = Published2.ConjugatingAut.classStabilizer U :=
  Subgroup.ext fun _ => forall_congr' fun _ => isConj_comm

end Published2.Links.ConjugatingAut
