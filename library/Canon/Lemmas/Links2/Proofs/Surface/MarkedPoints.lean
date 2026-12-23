import Canon.Lemmas.Links2.Proofs.Surface.MarkedMappingClassGroup
import Canon.Published2.MarkedPoints

/-!
# Diffeomorphisms with marked points and the permutations that they induce

The group of the orientation-preserving diffeomorphisms that map a set of marked points onto itself
is the same in both parts of the library, for every oriented manifold of finite dimension and every set of
marked points.  For a totally disconnected set, so that the mapping class groups are isomorphic, the
permutation of the marked points by a mapping class is the same too.

## Main results

* `diffeoGroup_eq`: the groups of diffeomorphisms.
* `perm_markedModEquiv`: the permutations of the marked points.
-/

open Published2.MarkedPoints Published2.Links.MarkedMappingClassGroup
open scoped Manifold ContDiff

namespace Published2.Links.MarkedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The diffeomorphisms of an oriented manifold with marked points** form the same group in both
parts of the library, for every set of marked points. -/
theorem diffeoGroup_eq (o : Manifold.Orientation I S) (P : Set S) :
    diffeoGroup o P = Canon.markedDiffeomorphismGroup o.toOther P :=
  SetLike.ext fun _ => mem_markedDiffeoGroup_iff o P

/-- **The permutation of the marked points by a mapping class** is the same in both parts of the library, for
every totally disconnected set of marked points. -/
theorem perm_markedModEquiv [T2Space S] (o : Manifold.Orientation I S) {P : Set S}
    (hP : IsTotallyDisconnected P) (c : Surface.MarkedMod o P) :
    Canon.MappingClassGroup.perm o.toOther P (markedModEquiv o hP c) = permutation o hP c := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  rfl

end Published2.Links.MarkedPoints
