/-
The diagram of genus zero of the three-sphere with analytic data.
-/
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The diagram of genus zero of the three-sphere with analytic data

The hemispheres of the unit sphere of `ℝ⁴`, no circle, the Riemann sphere as the equator, the
point `0` as basepoint and the round metric.  The symmetric product is one point.
-/

open scoped ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.HeegaardFloer

namespace SphereDiagram

/-- The zero-fold symmetric product has one point. -/
theorem subsingleton_symmetricProduct (S : Type*) [TopologicalSpace S] :
    Subsingleton (SymmetricProductSpace S 0) :=
  inferInstanceAs (Subsingleton (Sym S 0))

end SphereDiagram

end FurtherProofs.RationalSurgery.HeegaardFloer
