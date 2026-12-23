/-
The variations of a family of sections in the directions of the parameters.
-/
import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Variations of families of sections

## Main results

* `FurtherProofs.InstantonKnot.variation`: the variations of a family of sections in the
  directions of the parameters.
-/

open scoped Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The variations of a family of sections in the directions of the parameters. -/
def variation (B : P → M → V) (p : P) : P →ₗ[ℝ] M → V :=
  LinearMap.pi fun x => (fderiv ℝ (fun q => B q x) p : P →ₗ[ℝ] V)

@[simp]
theorem variation_apply (B : P → M → V) (p v : P) (x : M) :
    variation B p v x = fderiv ℝ (fun q => B q x) p v := rfl

end FurtherProofs.InstantonKnot

end
