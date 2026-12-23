/-
The temporal gauge of a connection on a cylinder.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution

/-!
# The temporal gauge

A connection on the cylinder over a Riemannian manifold `N` consists of a path of connections on `N`
and a function, its component in the direction of the line.  The gauge transformation `u` with
`u' = -A₀ u` that is one at the time zero removes this component.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_temporalGauge`: the temporal gauge.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Solutions with an imaginary coefficient have constant length. -/
theorem norm_linearSolution {c u : ℝ → ℍ[ℝ]} (hc : ∀ t, (c t).re = 0) (h0 : u 0 = 1)
    (hu : ∀ t, HasDerivAt u (c t * u t) t) (t : ℝ) : ‖u t‖ = 1 := by
  have h (s : ℝ) : HasDerivAt (fun s => ‖u s‖ ^ 2) 0 s := by
    refine (hu s).norm_sq.congr_deriv ?_
    have h1 : ⟪u s, c s * u s⟫ = 0 := by
      rw [Quaternion.inner_def, StarMul.star_mul, ← mul_assoc, Quaternion.self_mul_star]
      simp [hc s]
    rw [h1, mul_zero]
  have h1 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [h0, norm_one, one_pow] at h1
  nlinarith [norm_nonneg (u t)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}

/-- **The temporal gauge.** -/
theorem QuaternionBundle.exists_temporalGauge (F : QuaternionBundle T)
    {A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : F.cylinder.IsConnection A) :
    ∃ u ∈ F.cylinder.gaugeGroup, (∀ y, u (0, y) = 1) ∧
      ∀ p, F.cylinder.gaugeTransform u A p 0 = 0 := by
  have hs : F.toMetricBundle.cylinder.IsSmooth fun p => A p 0 :=
    (MetricBundle.isSmooth_forms_cylinder_iff.1 hA.1).1
  have hc (y : N) : Continuous fun t => A (t, y) 0 := continuous_iff_continuousAt.2 fun t =>
    (MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hs.isDiffAt _)).continuousAt
  choose u h0 hu using fun y => LinearEquationLine.exists_solution (hc y).neg
  have h1 (y : N) (t : ℝ) : ‖u y t‖ = 1 :=
    norm_linearSolution (fun t => by simp [hA.2 (t, y) 0]) (h0 y) (hu y) t
  have hus : F.toMetricBundle.cylinder.IsSmooth fun p => u p.2 p.1 := fun k => by
    have h2 := contMDiffOn_linearSolution (T.isOpen_source k)
      (u := F.toMetricBundle.cylinder.read k fun p => u p.2 p.1)
      (c := F.toMetricBundle.cylinder.read k fun p => -A p 0)
      ((hs.neg k).mono fun p hp => hp.2)
      (fun y _ => by
        exact (congrArg (F.turn k y) (h0 y)).trans (F.turn_one k y)) fun t y _ => by
          have h3 := (F.turn k y).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hu y t)
          refine h3.congr_deriv ?_
          exact F.turn_mul k y _ _
    exact h2.mono fun p hp => ⟨trivial, hp⟩
  refine ⟨fun p => u p.2 p.1, ⟨hus, fun p => h1 _ _⟩, h0, fun p => ?_⟩
  have h2 : F.cylinder.deriv 0 (fun p => u p.2 p.1) p = -A p 0 * u p.2 p.1 :=
    (MetricBundle.cylinder_deriv_zero (hus.isDiffAt p)).trans (hu p.2 p.1).deriv
  rw [QuaternionBundle.gaugeTransform_apply, h2, neg_mul, mul_neg, mul_assoc, add_neg_cancel]

end FurtherProofs.InstantonKnot
