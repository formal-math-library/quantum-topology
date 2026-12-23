/-
Gauge transforms of connections of an invariant bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms

/-!
# Gauge transforms of an invariant bundle

The gauge transforms of a connection over an orbifold are those of the invariant bundle on the
manifold over it.

* `FurtherProofs.Orbifold.IsInvariant.gaugeTransform_quaternionBundle`: the transforms.
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq)

noncomputable section

namespace FurtherProofs.Orbifold.IsInvariant

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F : InstantonKnot.QuaternionBundle T}
  {U : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : IsInvariant hT F.toMetricBundle U)
  (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q) {u : X → ℍ[ℝ]}

/-- **Gauge transforms.** -/
theorem gaugeTransform_quaternionBundle (hu : (hU.quaternionBundle hmul).IsSmooth u) {x : X}
    (hx : u x ≠ 0) (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (hU.quaternionBundle hmul).gaugeTransform u a x =
      F.gaugeTransform (pullSection U u) (pullForm hT U a) (lift x) := by
  have h1 := (hU.isBundleMap hmul).gaugeTransform_eq (A := pullForm hT U a)
    (u := pullSection U u) (mem_univ (lift x))
      (((hU.isSmooth_quaternionBundle hmul).1 hu).isDiffAt (lift x))
        ((hU.pullSection_lift u x).trans_ne hx)
  have h2 := QuaternionBundle.gaugeTransform_proj (y := lift x) (hu.isDiffAt (proj (lift x))) a
  rw [proj_lift] at h2
  refine h2.trans ((congrArg₂ (fun v b => (hU.quaternionBundle hmul).onCover.gaugeTransform v b
    (lift x)) (funext fun y => (LinearIsometryEquiv.symm_apply_apply _ _).symm)
      (funext fun y => ((add_zero _).trans (formMap_pullForm hT U a y)).symm)).trans (h1.trans ?_))
  ext i : 1
  rw [spin_base_lift, proj_lift]
  have h3 (v : ℍ[ℝ]) : (U (base (lift x)) (lift x)).symm v = v :=
    (LinearIsometryEquiv.symm_apply_eq _).2 (hU.apply_lift x v).symm
  refine (add_zero _).trans ((formMap_apply_eq _ _ _ i).trans ?_)
  simp [h3, Matrix.one_apply]

end FurtherProofs.Orbifold.IsInvariant
