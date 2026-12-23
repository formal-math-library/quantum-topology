/-
Tree reductions of series of Jacobi diagrams on strands.
-/
import Canon.Lemmas.Kontsevich.Bracketed.OpenLogarithm
import Canon.FurtherNotions.TreeReduction

/-!
# Equal tree reductions

Two series of Jacobi diagrams on strands have the same tree reduction in a degree when their terms
differ by diagrams with a cycle.

## Main results

* `FurtherNotions.treeReduction_eq_mkQ`: the tree reduction by the symmetrization isomorphism.
* `FurtherNotions.treeReduction_eq_treeReduction_iff`: equal tree reductions.
-/

open Jacobi FurtherNotions.BracketedIntegral

namespace FurtherNotions

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
  {z z' : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))}

/-- The tree reduction is the class of the diagrams with coloured legs that the symmetrization
isomorphism carries to the term of the series. -/
theorem treeReduction_eq_mkQ : treeReduction z n = (TangleSpace.cyclePart K _).mkQ
    ((Forest.strandSymm K m).symm (GradedCompletion.component _ n z)) :=
  congrArg (TangleSpace.cyclePart K _).mkQ <| (LinearEquiv.symm_apply_eq _).2
    ((Forest.strandSymm K m).apply_symm_apply _).symm

/-- The tree reduction vanishes exactly on combinations of diagrams with a cycle. -/
theorem treeReduction_eq_zero_iff : treeReduction z n = 0 ↔
    GradedCompletion.component _ n z ∈ TangleSpace.cyclePart K _ := by
  rw [treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    strandSymm_symm_mem_cyclePart_iff]

/-- **Equal tree reductions**: the terms differ by diagrams with a cycle. -/
theorem treeReduction_eq_treeReduction_iff : treeReduction z n = treeReduction z' n ↔
    GradedCompletion.component _ n z - GradedCompletion.component _ n z' ∈
      TangleSpace.cyclePart K _ := by
  rw [treeReduction_eq_mkQ, treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, ← map_sub, strandSymm_symm_mem_cyclePart_iff]

end FurtherNotions
