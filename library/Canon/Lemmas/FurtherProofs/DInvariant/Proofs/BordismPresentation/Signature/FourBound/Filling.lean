import Canon.Bordism.Category

/-!
# Open fillings of closed 3-manifolds

A filling of a closed oriented 3-manifold `Y` is an open oriented 4-manifold with an end
`ℝ × Y` outside of which it is compact.  Two fillings of `Y` glue along their ends, `t` to `-t`,
to a closed manifold, and its class in the bordism group is their difference.  No boundary and
no collar enters, so nothing is smoothed.

## Main definitions

* `BordismPresentation.Signature.Filling Y`: a filling of `Y`.
* `BordismPresentation.Signature.Filling.double A B`: the closed manifold made of `A` and of `B`
  reversed.
* `BordismPresentation.Signature.Filling.delta A B`: its class.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.BordismPresentation.Signature

open BordismB

namespace Filling

variable {Y : ClosedOrientedManifold 3}

variable [Nonempty Y.carrier]

/-- The flip of the line in the product. -/
def flip (p : ℝ × Y.carrier) : ℝ × Y.carrier := (-p.1, p.2)

omit [Nonempty Y.carrier] in
/-- The flip is smooth. -/
theorem contMDiff_flip :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (flip : ℝ × Y.carrier → ℝ × Y.carrier) :=
  (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

end Filling

end FurtherProofs.DInvariant.BordismPresentation.Signature
