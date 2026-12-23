import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Published3.Coxeter.Root

/-!
# The roots of a Coxeter group, twice

The proofs on Artin groups call a vector a root of a Coxeter group if it is a translate of a basis
vector. These vectors are the official root system.

## Main results

* `Published3.Links.CoxeterRoots.isRoot_iff_mem_rootSystem`
-/

namespace Published3.Links.CoxeterRoots

/-- A vector is a root in the sense of the proofs exactly when it belongs to the official root
system. -/
theorem isRoot_iff_mem_rootSystem {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    (α : B → ℝ) : GarsideBaxter.IsRoot M α ↔ α ∈ Coxeter.rootSystem M := by
  unfold GarsideBaxter.IsRoot Coxeter.rootSystem Coxeter.root
  refine exists₂_congr fun w s => ?_
  congr!

end Published3.Links.CoxeterRoots
