/-
The fibres of the suspension over the corners of the planes, with their normal frames.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting

/-!
# The fibres of the suspension

A pair of points of the planes has a fibre in the product of a manifold with the planes.  Over a
corner the tangent spaces of the two circles are real lines and imaginary lines.

## Main definitions

* `SeidelSmith.fibreInclusion`: the inclusion of the fibre, for any product.
* `SeidelSmith.cornerNormal`: its normal frame, by which real vectors go to the tangent spaces of
  the unit circles.
-/

open HeegaardFloer FarFloer.Signs FloerAnalysis

noncomputable section

namespace SeidelSmith

/-- The inclusion of the first factor of a product over a point of the second. -/
def fibreInclusion {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] (ζ : B) : C(M, M × B) :=
  (ContinuousMap.id M).prodMk (ContinuousMap.const M ζ)

/-- The normal frame over a corner: `ℝ^2` goes to the tangent spaces of the unit circles. -/
def cornerNormal {d : ℕ} {M : Type*} (_ : M) :
    (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ) :=
  (joinSplitting d (1 + 1)).inr.comp (Gauge.mulI (1 + 1))

end SeidelSmith
