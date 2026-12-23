import Canon.Lemmas.NgDGA.Tame
import Canon.Published2.KnotDGA.TameAutomorphism

/-!
# Tame automorphisms of a free graded algebra

The elementary maps, the permutations of the generators and the tame maps of the proofs about the
differential graded algebra of a knot are the official ones, with the differentials zero. This holds
for all rings of coefficients and all generators with degrees in the natural numbers.

## Main results

* `Published2.Links.KnotDGA.isElem_iff`, `Published2.Links.KnotDGA.isPermMap_iff`
* `Published2.Links.KnotDGA.tame_eq`
-/

namespace Published2.Links.KnotDGA

variable {R : Type*} [CommRing R] {X : Type*} {deg : X → ℕ}

/-- The elementary maps of the proofs are the official elementary automorphisms between the free
algebras without a differential. -/
theorem isElem_iff {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    NgDGA.IsElem deg F ↔ KnotContact.IsElementaryAutomorphism deg 0 0 F :=
  ⟨fun h => ⟨h, fun _ => map_zero F⟩, And.left⟩

/-- The permutations of the generators of the proofs are the official ones. -/
theorem isPermMap_iff {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    NgDGA.IsPermMap deg F ↔ Published2.KnotDGA.IsGeneratorPermutation deg F :=
  Iff.rfl

/-- The tame maps of the proofs are the official monoid of tame automorphisms. -/
theorem tame_eq (R : Type*) [CommRing R] (deg : X → ℕ) :
    NgDGA.tame R deg = Published2.KnotDGA.tameMonoid R deg :=
  congrArg Submonoid.closure (Set.ext fun _ => or_congr isElem_iff isPermMap_iff)

end Published2.Links.KnotDGA
