import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspPlane
import Canon.Published2.Hyperbolic.PoissonKernel

/-!
# The Poisson kernel of the upper half-space

The kernel that the proofs attach to a point of hyperbolic 3-space and a point of the boundary plane
is the official Poisson kernel, at all points.

## Main statements

* `Published2.Links.Hyperbolic.planeKernel_toOther`
-/

namespace Published2.Links.Hyperbolic

/-- The kernel of a point of the upper half-space on the boundary plane is the Poisson kernel. -/
theorem planeKernel_toOther (p : _root_.Hyperbolic.UpperHalfSpace) (w : ℂ) :
    Canon.UpperHalfSpace3.planeKernel p.toOther w = Published2.Hyperbolic.poissonKernel p w := by
  rw [Canon.UpperHalfSpace3.planeKernel, Published2.Hyperbolic.poissonKernel, ← Complex.normSq_neg,
    neg_sub]
  rfl

end Published2.Links.Hyperbolic
