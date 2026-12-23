/-
The perturbed Hessian on paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian.Core
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The Hessian without kernel

The perturbed Hessian takes smooth paths of pairs to smooth paths.  If it has no kernel, it is
bounded below, so the operator `d/dt + H` on the cylinder is bounded below as well.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isSliceOperator_hessian`: the Hessian.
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

/-- Smooth sections do not depend on the connection. -/
private theorem MetricBundle.isSmooth_congr {F F' : MetricBundle T V} (h : F.turn = F'.turn)
    {u : N → V} : F.IsSmooth u ↔ F'.IsSmooth u :=
  forall_congr' fun k => by
    rw [show F.read k u = F'.read k u from funext fun x => congrArg (fun t => t k x (u x)) h]

private theorem MetricBundle.restrict_turn_eq [FiniteDimensional ℝ V] {F F' : MetricBundle T V}
    {V₀ : Submodule ℝ V} (h : F.IsInvariant V₀) (h' : F'.IsInvariant V₀) (ht : F.turn = F'.turn) :
    (restrict h).turn = (restrict h').turn :=
  funext fun k => funext fun x => LinearIsometryEquiv.ext fun v =>
    Subtype.ext (congrArg (fun t => t k x v) ht)

end Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}

/-- The extended Hessian takes smooth paths to smooth paths. -/
theorem QuaternionBundle.isSmooth_hessian_path (hA : F.forms.IsSmooth A)
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) :
    F.imaginaryPairs.cylinder.IsSmooth fun p => F.hessian hA (hu.path p.1) p.2 := by
  have h : (F.recentre hA).imaginaryPairs.turn = F.imaginaryPairs.turn :=
    MetricBundle.restrict_turn_eq _ _ rfl
  have h' : (F.recentre hA).imaginaryPairs.cylinder.turn = F.imaginaryPairs.cylinder.turn :=
    congrArg (fun t k (p : ℝ × N) => t k p.2) h
  simp only [hessian_recentre]
  exact (MetricBundle.isSmooth_congr h').1
    ((F.recentre hA).isParallelSymbol_imaginaryPairs.isSmooth_operator_path
      ((MetricBundle.isSmooth_congr h').2 hu))

variable [MeasurableSpace N] [BorelSpace N] {S : SliceTerm F} (hA : F.IsConnection A)

/-- The term of a perturbation takes smooth paths to smooth paths. -/
theorem SliceTerm.isSmooth_hessianTerm_path (hu : F.imaginaryPairs.cylinder.IsSmooth u) :
    F.imaginaryPairs.cylinder.IsSmooth fun p => S.hessianTerm hA (hu.path p.1) p.2 := by
  have h1 : F.IsConnectionPath fun t y => (u (t, y)).1.snd :=
    ⟨((isParallel_sndL (F := F.toMetricBundle) (F' := F.forms)).comp
      (MetricBundle.isParallel_subtype _)).cylinder.isSmooth hu, fun t y i => (u (t, y)).2.2 i⟩
  have h2 : (F.toMetricBundle.cylinder.prod F.forms.cylinder).IsSmooth fun p : ℝ × N =>
      WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv A (fun y => (u (p.1, y)).1.snd) p.2) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero,
      (S.isConnectionPath_deriv hA.path h1).isSmooth⟩
  have h3 : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun p : ℝ × N =>
      WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv A (fun y => (u (p.1, y)).1.snd) p.2) := h2
  have h4 := (MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms)).cylinder.isSmooth h3
  refine (funext fun p => ?_ : _ = fun p : ℝ × N => S.hessianTerm hA (hu.path p.1) p.2) ▸ h4
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (S.hessianTerm hA (hu.path p.1) p.2)

/-- **The Hessian without kernel** is bounded below. -/
theorem SliceTerm.exists_isSliceOperator_hessian (hker : ∀ v, S.hessian hA v = 0 → v = 0) :
    ∃ c > 0, IsSliceOperator (S.hessian hA) (S.hessian hA) c := by
  obtain ⟨-, c, hc, h⟩ := (S.solvableOperator_hessian hA).exists_gap hker
  have hs {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
      (hu : F.imaginaryPairs.cylinder.IsSmooth u) :
      F.imaginaryPairs.cylinder.IsSmooth fun p => S.hessian hA (hu.path p.1) p.2 :=
    (QuaternionBundle.isSmooth_hessian_path hA.1 hu).add (S.isSmooth_hessianTerm_path hA hu)
  exact ⟨c, hc, (isNormalPair_of_isSymmetric (S.isSymmetric_hessian hA) h).isPathBounded hc.le, hs,
    hs⟩

end FurtherProofs.InstantonKnot
