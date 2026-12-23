import Canon.Lemmas.Filtration.Collapse
import Canon.Published.Homology.BoundaryDepth

/-!
# The boundary depth of a filtered complex

The predicates `FilteredComplex.HasBoundaryDepth` and `Published.Homology.HasBoundaryDepthLE` both
say that the boundary depth of a differential for a decreasing filtration is at most `b`. They are
equal.

## Main results

* `Published.Links.BoundaryDepth.hasBoundaryDepth_iff`: the two predicates agree.
-/

namespace Published.Links.BoundaryDepth

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- `FilteredComplex.HasBoundaryDepth` is `Published.Homology.HasBoundaryDepthLE`, for every
endomorphism `d` of a module, every family `F` of submodules and every bound `b`. -/
theorem hasBoundaryDepth_iff (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (b : ℤ) :
    FilteredComplex.HasBoundaryDepth d F b ↔ Published.Homology.HasBoundaryDepthLE d F b :=
  Iff.rfl

end Published.Links.BoundaryDepth
