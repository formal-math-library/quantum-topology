import Canon.Geometry.Manifold.SmoothSingularChains
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Functionals on three-chains that vanish on images of cycles

Let `N` be a manifold in which maps that are smooth near compact subsets of vector spaces of
dimension at most three extend smoothly.  An additive function on smooth three-chains of `N` that
vanishes on the images of cycles of `ℝ³` and of the three-sphere vanishes on every cycle.  Indeed,
up to a function of its faces each simplex is flattened to a map of `ℝ³` that is constant near
infinity, and the latter is a map of the sphere.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

/-- The standard simplex as a simplex of affine space: its affine coordinates. -/
def SmoothSimplex.standard (k : ℕ) : SmoothSimplex 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) k :=
  ⟨fun u => Fin.tail u.1, univ, Fin.tail, isOpen_univ, subset_univ _,
    (contDiff_pi.2 fun j : Fin k => contDiff_apply ℝ ℝ j.succ).contMDiff.contMDiffOn, fun _ => rfl⟩

end FurtherProofs.DInvariant.Manifold
