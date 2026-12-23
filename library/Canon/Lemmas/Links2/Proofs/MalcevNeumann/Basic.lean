/-
The division ring of Malcev–Neumann series supported in a subgroup, in two versions.
-/
import Canon.Lemmas.GroupTheory.BiOrder.MalcevNeumannField
import Canon.Lemmas.Links2.Proofs.GroupTheory.MalcevNeumann
import Canon.Published2.MalcevNeumann.Subfield

/-!
# Malcev–Neumann series supported in a subgroup

The proofs about ordered groups have their own ring of Malcev–Neumann series, which is isomorphic to
the published one.  The isomorphism takes the series supported in a subgroup to the series supported
in this subgroup.

## Main result

* `Published2.Links.MalcevNeumann.comap_subfield`
-/

namespace Published2.Links.MalcevNeumann

/-- The series supported in a subgroup correspond under the isomorphism of the two rings of
Malcev–Neumann series. -/
theorem comap_subfield (G K : Type*) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    [DivisionRing K] (H : Subgroup G) :
    (Published2.MalcevNeumann.subfield isBiOrdering K H).comap (seriesEquiv G K).toRingHom =
      Group.BiOrder.Series.subfield H :=
  rfl

end Published2.Links.MalcevNeumann
