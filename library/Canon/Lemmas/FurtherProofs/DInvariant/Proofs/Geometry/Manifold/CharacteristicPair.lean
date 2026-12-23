import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Characters with a given curvature

A smooth form `Ω` with integral periods whose integral over every boundary is zero is the
curvature of a differential character: the homomorphism `∂B ↦ ∫_B Ω` modulo `ℤ` on boundaries
extends to all chains since `ℝ/ℤ` is divisible, a lift of the extension to real numbers is a
cochain `T`, and `B ↦ ∫_B Ω - T (∂B)` is an integral cocycle.

## Main results

* `FurtherProofs.DInvariant.Manifold.chainBoundary_chainBoundary`: the boundary of a boundary is
  zero. -/

open CategoryTheory

open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The boundary of a boundary is zero. -/
theorem chainBoundary_chainBoundary (k : ℕ) (B : SmoothSimplex I M (k + 2) →₀ ℤ) :
    chainBoundary k (chainBoundary (k + 1) B) = 0 := by
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((smoothSingularChainComplex I M).d_comp_d (k + 2) (k + 1) k)) B

end FurtherProofs.DInvariant.Manifold
