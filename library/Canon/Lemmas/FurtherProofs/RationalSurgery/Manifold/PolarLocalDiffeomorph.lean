/-
Local diffeomorphisms of normed spaces: the inverse function theorem, polar coordinates and
holomorphic functions.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local diffeomorphisms of normed spaces

A smooth map of finite-dimensional normed spaces with bijective derivative at a point is a local
diffeomorphism there.  So are polar coordinates away from radius zero and holomorphic functions
at the points where the derivative is not zero.

## Main results

* `Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective`.
-/

open Filter Topology Complex Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth map with bijective derivative at a point is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_hasFDerivAt_bijective {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hd : HasFDerivAt f f' x) (hb : Bijective f') :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (hf.mono fun _ h => h.contMDiffAt) (by rw [mfderiv_eq_fderiv, hd.fderiv]; exact hb)

end FurtherProofs.RationalSurgery.Manifold

end
