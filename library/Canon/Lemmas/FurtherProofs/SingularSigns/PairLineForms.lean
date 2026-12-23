/-
The operators over the cylinder on pairs are those on forms.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLines

/-!
# Operators on pairs and on forms

## Main results

* `FurtherProofs.Orbifold.SliceDatum.pairLine_eq`: the operators over the cylinder on pairs are
  those on forms.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Set Filter SingularInstanton UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)}

namespace SliceDatum

/-- The operators over the cylinder on pairs are those on forms. -/
theorem pairLine_eq (b : ℝ →ᵇ N.ZeroTerm) : N.pairLine b =
    (toPairs N.frame).toContinuousLinearMap ∘L N.line b ∘L
      N.bundle.toPairJets.symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun J => ((toPairs_line_eq b _).trans
    (congrArg (N.pairLine b) (N.bundle.toPairJets.apply_symm_apply J))).symm

end SliceDatum

end FurtherProofs.Orbifold
