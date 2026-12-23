import Canon.Bordism.Category
import Canon.Bordism.Morse
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic

/-!
# The bound for negative definite fillings from its pieces

A connected negative definite filling less a ball is, up to cobordisms with the same lattice, a
negative definite cobordism of one- and two-handles from the three-sphere to a rational homology
sphere followed by a rational homology cobordism of two- and three-handles.  The first raises the
correction term by at least `(c₁² + b₂) / 4` and the second does not lower it.

## Main definitions

* `FloerAnalysis.HasHandlesIn W I`: an adapted Morse function has only indices in `I`.
* `FloerAnalysis.RaisesCorrectionTerm W`: the inequality between the ends of a cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- The bordism has an adapted Morse function all of whose indices lie in `I`: it is made of the
product of the incoming end and handles of these indices. -/
def HasHandlesIn (W : BordismB M N) (I : Set ℕ) : Prop :=
  ∃ F : BordismB.AdaptedMorseFunction W, ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
    Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ I

end FurtherProofs.DInvariant.FloerAnalysis
