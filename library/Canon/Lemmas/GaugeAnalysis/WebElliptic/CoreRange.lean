/-
The range of a formally symmetric elliptic operator for a Riemannian metric of the bundle.
-/
import Mathlib.Topology.VectorBundle.Riemannian
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SmoothRange

/-!
# Symmetric elliptic operators and Riemannian metrics of bundles

An elliptic operator that is symmetric for the integral of a smooth Riemannian metric of its bundle
has as range the orthogonal of its kernel.  The metric is an argument, so that it can be given on
bundles whose fibres carry no norm.

## Main results

* `GaugeAnalysis.exists_apply_eq_of_symm`: the range is the orthogonal of the kernel.
-/

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace Bundle

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A symmetric elliptic operator of positive order has every section orthogonal to its kernel in
its range. -/
theorem exists_apply_eq_of_symm
    (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (q : RiemannianMetric V)
    (hsmooth : ∀ s t : contMDiffSections (𝓡 n) ℝ F V,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun p => q.inner p (s.1 p) (t.1 p))
    {m : ℕ} (hm : 1 ≤ m)
    {D : contMDiffSections (𝓡 n) ℝ F V →ₗ[ℝ] contMDiffSections (𝓡 n) ℝ F V}
    (hD : IsEllipticOperator m D)
    (hsymm : ∀ s t : contMDiffSections (𝓡 n) ℝ F V,
      ∫ p, q.inner p ((D s).1 p) (t.1 p) ∂Riemannian.volumeMeasure G =
        ∫ p, q.inner p (s.1 p) ((D t).1 p) ∂Riemannian.volumeMeasure G)
    (t : contMDiffSections (𝓡 n) ℝ F V)
    (hperp : ∀ u, D u = 0 → ∫ p, q.inner p (u.1 p) (t.1 p) ∂Riemannian.volumeMeasure G = 0) :
    ∃ s, D s = t := by
  let _ : RiemannianBundle V := ⟨q⟩
  have : IsSmoothHermitianBundle (𝓡 n) ℝ F V := ⟨hsmooth⟩
  have hadj : IsFormalAdjoint (𝕜 := ℝ) (V := V) (W := V) G D D := hsymm
  exact exists_apply_eq_of_isEllipticOperator hm hD hadj t fun u hu =>
    hperp u (LinearMap.mem_ker.1 hu)

end GaugeAnalysis

end
