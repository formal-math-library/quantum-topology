/-
Parallel frames of trivial bundles over quotients by finite groups.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.FlatFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Bundle

/-!
# Parallel frames over quotients by finite groups

A finite group which acts on a manifold and on the quaternions acts on the trivial bundle.  Over the
manifold the bundle over the quotient has a parallel frame.

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.isFlatFrame`
-/

open scoped Manifold ContDiff Quaternion
open Manifold

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G] [Finite G]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N] [MulAction G N]
  {X : Type*} [TopologicalSpace X] {p : N → X} {h : IsFiniteQuotient I G p} {n : ℕ}
  {T : InstantonKnot.MetricFrame I N n} {U : G → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The parallel frame** of the bundle over the quotient. -/
theorem isFlatFrame {hT : ∀ g, T.IsIsometry T (h.move g)}
    (hU : IsAction hT (InstantonKnot.QuaternionBundle.trivial T).toMetricBundle fun g _ => U g)
    (hm : ∀ g q r, U g (q * r) = U g q * U g r) :
    letI := h.orbifoldSpace
    (quaternionBundle hU fun g _ => hm g).IsFlatFrame fun y => U (h.base y) := by
  let _ := h.orbifoldSpace
  have h1 (q : ℍ[ℝ]) (y : N) : hU.coverBundle.IsSmoothAt (fun y => (U (h.base y)).symm q) y := by
    rw [IsAction.isSmoothAt_coverBundle]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact InstantonKnot.MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const
  refine ⟨fun y => hm _, h1, fun i q (y : N) => ?_⟩
  refine (U (h.base y)).injective ((IsAction.deriv_coverBundle (h1 q y).isDiffAt i).trans ?_)
  rw [map_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [LinearIsometryEquiv.apply_symm_apply]
  refine (congrArg _ ((InstantonKnot.MetricBundle.deriv_trivial j _ y).trans
    (frameDeriv_fun_const _ j q y))).trans (smul_zero _)

end FurtherProofs.Orbifold.IsFiniteQuotient
