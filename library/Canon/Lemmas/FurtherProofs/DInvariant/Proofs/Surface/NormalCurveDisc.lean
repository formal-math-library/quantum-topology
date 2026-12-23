import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.CurveCrossings
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Curve systems, discs and free homotopy

A closed curve which runs on the boundary of a smooth disc is freely homotopic to a constant
curve.  Hence a curve system none of whose curves is null-homotopic sweeps out a smooth
multicurve, and by the multicurve basis of the skein algebra at `A = -1` over the integers two
such curve systems which are freely homotopic curve by curve sweep out isotopic multicurves.

## Main results

* `FurtherProofs.DInvariant.Surface.IsCurveSystem.isSmoothSimpleClosedCurve`,
  `FurtherProofs.DInvariant.Surface.IsCurveSystem.pairwise_disjoint_range`: the curves of a curve
  system sweep out pairwise disjoint smooth simple closed curves. -/

open scoped Manifold ContDiff

open Set

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- The curves of a curve system sweep out smooth simple closed curves. -/
theorem IsCurveSystem.isSmoothSimpleClosedCurve {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (i : Fin n) : IsSmoothSimpleClosedCurve (range (γ i)) :=
  ⟨γ i, hγ.contMDiff i, hγ.periodic i,
    fun t => Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2))
      (hγ.mfderiv_ne_zero i t),
    fun t t' h => (hγ.eq_imp i i t t' h).2, hγ.isInteriorPoint i, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The curves of a curve system are pairwise disjoint. -/
theorem IsCurveSystem.pairwise_disjoint_range {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) : Pairwise (Function.onFun Disjoint fun i => range (γ i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
  exact hij (hγ.eq_imp i j t t' ht'.symm).1

end FurtherProofs.DInvariant.Surface
