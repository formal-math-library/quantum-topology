import Canon.Lemmas.Links3.Proofs.TensorCat.GradedVect
import Canon.Other.Proofs.Category.ThreeCocycle
import Canon.Published3.GroupCohomology.CyclicThreeCocycle

/-!
# The standard 3-cocycles of a finite cyclic group

The 3-cocycle of `ℤ/n` that the proofs attach to a root of unity `ζ` is the official one, with the
value `ζ ^ i` at the residues `i`, `j`, `k` when the sum of `j` and `k` has a carry, and `1`
otherwise.

## Main result

* `Published3.Links.CyclicThreeCocycle.cyclic_eq`
-/

namespace Published3.Links.CyclicThreeCocycle

/-- **The standard 3-cocycle** of a cyclic group for a root of unity is the official one. -/
theorem cyclic_eq {M : Type*} [CommMonoid M] (n : ℕ) [NeZero n] (ζ : rootsOfUnity n M) :
    Canon.ThreeCocycle.cyclic n ζ =
      VecG.cocycleEquiv (cyclicThreeCocycle n (ζ : Mˣ) ((mem_rootsOfUnity n _).1 ζ.2)) :=
  rfl

end Published3.Links.CyclicThreeCocycle
