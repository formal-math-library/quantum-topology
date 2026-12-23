/-
The Sobolev space of the strip with one boundary condition.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace

/-!
# The Sobolev space of the strip with one boundary condition

The proofs on punctured strips use the maps of class `W^{1,p}` on the strip with values in one fixed
subspace on both edges, `FloerAnalysis.Punctured.chartSpace`.  This is the official space
`FloerAnalysis.stripBoundarySpace` for two constant paths of subspaces.
-/

open FloerAnalysis
open scoped ENNReal

namespace Published2.Links.StripSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The space of the proofs is the official one for the paths of subspaces that are constant at the
given one, on both edges. -/
theorem chartSpace_eq (R : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Punctured.chartSpace R p = stripBoundarySpace (fun _ => R) (fun _ => R) p :=
  rfl

end Published2.Links.StripSpace
