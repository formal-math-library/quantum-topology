import Canon.HomologyCylinder.Johnson

/-!
# Loops in the boundary of the surface

The two embeddings of a homology cylinder agree on the boundary circle, so they send the class of
a loop in that circle to the same element of the fundamental group.

## Main results

* `HomologyCylinder.piMinus_eq_piPlus_of_subset_boundary`: equal images of a boundary loop.
-/

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The two embeddings send a loop in the boundary circle to the same class. -/
theorem piMinus_eq_piPlus_of_subset_boundary (γ : Path S.basepoint S.basepoint)
    (hγ : ∀ t, γ t ∈ S.boundary) :
    M.piMinus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      M.piPlus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  rw [piMinus, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk ((γ.map M.minus.continuous).cast
    (M.eq_on_boundary S.basepoint S.basepoint_mem) (M.eq_on_boundary S.basepoint S.basepoint_mem)) =
    Path.Homotopic.Quotient.mk (γ.map M.plus.continuous)
  refine congrArg _ (Path.ext (funext fun t => ?_))
  exact (M.eq_on_boundary (γ t) (hγ t)).symm

end HomologyCylinder
