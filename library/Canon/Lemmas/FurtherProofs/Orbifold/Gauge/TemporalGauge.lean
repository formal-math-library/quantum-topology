/-
The temporal gauge of a connection on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TemporalGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms

/-!
# The temporal gauge over orbifolds

A connection on the cylinder over a Riemannian orbifold `X` consists of a path of connections on `X`
and a function, its component in the direction of the line.  The gauge transformation `u` with
`u' = -A₀ u` that is one at the time zero removes this component.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_temporalGauge`: the temporal gauge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **The temporal gauge.** -/
theorem QuaternionBundle.exists_temporalGauge (F : QuaternionBundle T)
    {A : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : F.cylinder.IsConnection A) :
    ∃ u ∈ F.cylinder.gaugeGroup, (∀ x, u (0, x) = 1) ∧
      ∀ p, F.cylinder.gaugeTransform u A p 0 = 0 := by
  have hs : F.toMetricBundle.cylinder.IsSmooth fun p => A p 0 :=
    (MetricBundle.isSmooth_forms_cylinder_iff.1 hA.1).1
  have hc (x : X) : Continuous fun t => A (t, x) 0 := continuous_iff_continuousAt.2 fun t =>
    (MetricBundle.hasDerivAt_cylinder (p := (t, x)) (hs.isDiffAt _)).continuousAt
  choose u h0 hu using fun x => LinearEquationLine.exists_solution (hc x).neg
  have h1 (x : X) (t : ℝ) : ‖u x t‖ = 1 :=
    InstantonKnot.norm_linearSolution (fun t => by simp [hA.2 (t, x) 0]) (h0 x) (hu x) t
  have hus : F.toMetricBundle.cylinder.IsSmooth fun p => u p.2 p.1 := fun k => by
    have h2 := InstantonKnot.contMDiffOn_linearSolution (T.cover.isOpen_source k)
      (u := F.cover.cylinder.read k fun p => u (proj p.2) p.1)
      (c := F.cover.cylinder.read k fun p => -A (p.1, proj p.2) 0)
      ((hs.neg k).mono fun p hp => hp.2)
      (fun y _ => by
        exact (congrArg (F.cover.turn k y) (h0 (proj y))).trans (F.onCover.turn_one k y))
      fun t y _ => by
        have h3 := (F.cover.turn k y).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
          (hu (proj y) t)
        exact h3.congr_deriv (F.turn_mul k y _ _)
    exact h2.mono fun p hp => ⟨trivial, hp⟩
  refine ⟨fun p => u p.2 p.1, ⟨hus, fun p => h1 _ _⟩, h0, fun p => ?_⟩
  have h2 : F.cylinder.deriv 0 (fun p => u p.2 p.1) p = -A p 0 * u p.2 p.1 :=
    (MetricBundle.cylinder_deriv_zero (hus.isDiffAt p)).trans (hu p.2 p.1).deriv
  rw [QuaternionBundle.gaugeTransform_apply, h2, neg_mul, mul_neg, mul_assoc, add_neg_cancel]

end FurtherProofs.Orbifold
