/-
A connection over an orbifold as the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RecentreCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Twist

/-!
# Change of the reference connection over orbifolds

Every connection of a bundle of quaternion algebras over an orbifold can be made the reference
connection.  The gauges and the smooth sections stay the same, and the covariant derivatives of
sections and forms for the connection become the derivatives of the new bundle.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.recentre`: the bundle with another reference
  connection.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gradient_recentre`,
  `FurtherProofs.Orbifold.QuaternionBundle.extDeriv_recentre`,
  `FurtherProofs.Orbifold.QuaternionBundle.divergence_recentre`: derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_recentre`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The brackets with a smooth form are a form with values in the skew maps. -/
theorem isSkewForm_bracket (hA : F.forms.IsSmooth A) : F.IsSkewForm fun i x =>
    LinearMap.mulLeft ℝ (A x i) - LinearMap.mulRight ℝ (A x i) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  InstantonKnot.QuaternionBundle.isSkewForm_bracket (F := F.onCover) hA

/-- The bundle with the connection `A` as its reference connection. -/
def recentre (F : QuaternionBundle T) (hA : F.forms.IsSmooth A) : QuaternionBundle T :=
  F.twist (isSkewForm_bracket hA) fun i x p q => by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring

variable (hA : F.forms.IsSmooth A)

/-- The new bundle on the manifold over the orbifold. -/
theorem onCover_recentre : (F.recentre hA).onCover = F.onCover.recentre hA := rfl

/-- The covariant derivative of a section along a vector of the frame. -/
theorem deriv_recentre (i : Fin n) (f : X → ℍ[ℝ]) (x : X) :
    (F.recentre hA).deriv i f x = F.deriv i f x + ⁅A x i, f x⁆ :=
  MetricBundle.deriv_twist (isSkewForm_bracket hA) i f x

/-- The covariant derivative of a section. -/
theorem gradient_recentre (f : X → ℍ[ℝ]) : (F.recentre hA).gradient f = F.covForm A f :=
  funext fun x => PiLp.ext fun i => deriv_recentre hA i f x

/-- The covariant derivative of a form. -/
theorem forms_deriv_recentre (i : Fin n) (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X)
    (j : Fin n) :
    (F.recentre hA).forms.deriv i a x j = F.forms.deriv i a x j + ⁅A x i, a x j⁆ := by
  have h := InstantonKnot.QuaternionBundle.forms_deriv_recentre (F := F.onCover) hA i (a ∘ proj)
    (lift x) j
  rw [Function.comp_apply, Function.comp_apply, proj_lift] at h
  exact h

/-- The covariant exterior derivative. -/
theorem extDeriv_recentre (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : X) :
    (F.recentre hA).extDeriv a i j x = F.covExtDeriv A a i j x := by
  rw [covExtDeriv_eq]
  exact InstantonKnot.QuaternionBundle.extDeriv_recentre (F := F.onCover) hA (a ∘ proj) i j (lift x)

/-- The covariant divergence. -/
theorem divergence_recentre (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    (F.recentre hA).divergence a x = F.divergence a x + ∑ i, ⁅A x i, a x i⁆ := by
  rw [MetricBundle.divergence, MetricBundle.divergence, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => forms_deriv_recentre hA i a x i

omit hA in
/-- **The curvature** does not depend on the reference connection. -/
theorem curvature_recentre (hA : F.IsConnection A) (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (F.recentre hA.1).curvature a = F.curvature (A + a) :=
  funext fun i => funext fun j => funext fun x => congrFun (congrFun (congrFun
    (InstantonKnot.QuaternionBundle.curvature_recentre (isConnection_comp_proj_iff.2 hA)
      (a ∘ proj)) i) j) (lift x)

end FurtherProofs.Orbifold.QuaternionBundle
