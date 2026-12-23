/-
Closed 3-manifolds spun from planar domains.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Spun planar domains

A smooth function `f` on the plane with compact sublevel set `f ≤ 0` and regular zero set spins
to the closed 3-manifold `f p + ‖v‖² = 0` in `ℝ² × ℝ²`: over an inner point of the domain it has
a circle, over a boundary point a single point.  For the disc it is the 3-sphere, and for the
disc with `g` holes it is the double of the handlebody of genus `g`.

## Main definitions

* `Manifold.SpunDomain.IsDefining f`: the conditions on `f`.
-/

open scoped ContDiff Topology
open Module

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold.SpunDomain

/-- The plane of the planar domains. -/
@[reducible] def Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The function `f` defines a compact planar domain with smooth boundary: it is smooth, its
differential does not vanish at its zeros, and the domain `f ≤ 0` is compact. -/
structure IsDefining (f : Plane → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The boundary of the domain is regular. -/
  fderiv_ne_zero : ∀ p, f p = 0 → fderiv ℝ f p ≠ 0
  /-- The domain is compact. -/
  isCompact : IsCompact {p | f p ≤ 0}

end FurtherProofs.RationalSurgery.Manifold.SpunDomain
