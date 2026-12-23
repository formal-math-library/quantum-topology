/-
The perturbed Hessian on paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound

/-!
# Parallel maps over the cylinder

* `FurtherProofs.InstantonKnot.IsParallel.cylinder`: parallel maps are parallel on the cylinder.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isSmooth_operator_path`: an operator with a
  parallel symbol takes smooth paths to smooth paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- Parallel maps are parallel on the cylinder. -/
theorem IsParallel.cylinder {L : V →ₗ[ℝ] W} (hL : IsParallel F F' L) :
    IsParallel F.cylinder F'.cylinder L where
  turn {k p} hk v := hL.turn (k := k) (x := p.2) hk v
  form {k p} hk i v := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (map_zero L).symm
    · exact hL.form (k := k) (x := p.2) hk i v

end Parallel

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}

/-- **An operator with a parallel symbol takes smooth paths to smooth paths.** -/
theorem IsParallelSymbol.isSmooth_operator_path (h : IsParallelSymbol F F' γ) {u : ℝ × N → V}
    (hu : F.cylinder.IsSmooth u) :
    F'.cylinder.IsSmooth fun p => h.operator (hu.path p.1) p.2 := by
  have h1 := (isParallelSymbol_iff.1 h).cylinder.isSmooth
    (MetricBundle.isSmooth_forms_cylinder_iff.1 (MetricBundle.isSmooth_gradient hu)).2
  refine (funext fun p => ?_ : _ = fun p => _) ▸ h1
  exact congrArg (symbolMap γ)
    (PiLp.ext fun i => MetricBundle.cylinder_deriv_succ (hu.isDiffAt p) i)

end Operator

end FurtherProofs.InstantonKnot
