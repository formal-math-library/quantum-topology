/-
Groups with separable quasiconvex subgroups in two versions.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable
import Canon.Published2.GroupTheory.QCERF

/-!
# Groups with separable quasiconvex subgroups

The proofs about special cube complexes have their own name for the property that the quasiconvex
subgroups of a group are separable.

## Main result

* `Published2.Links.hasSeparableQuasiconvexSubgroups_iff`
-/

namespace Published2.Links

/-- The two versions of the property that the quasiconvex subgroups of a group are separable are
the same. -/
theorem hasSeparableQuasiconvexSubgroups_iff (G : Type*) [Group G] :
    Group.HasSeparableQuasiconvexSubgroups G ↔ IsQCERF G :=
  Iff.rfl

end Published2.Links
