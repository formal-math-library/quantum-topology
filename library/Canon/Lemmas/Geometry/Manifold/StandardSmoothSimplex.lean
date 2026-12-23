/-
The standard simplex as a smooth simplex.
-/
import Canon.Geometry.Manifold.SmoothSingularChains
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The standard simplex as a smooth simplex

The standard simplex as a simplex of affine space (`Manifold.SmoothSimplex.standard`).
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {A : Type*} [AddCommGroup A]

/-- The standard simplex as a simplex of affine space: its affine coordinates. -/
def SmoothSimplex.standard (k : ℕ) : SmoothSimplex 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) k :=
  ⟨fun u => Fin.tail u.1, univ, Fin.tail, isOpen_univ, subset_univ _,
    (contDiff_pi.2 fun j : Fin k => contDiff_apply ℝ ℝ j.succ).contMDiff.contMDiffOn, fun _ => rfl⟩

end Manifold
