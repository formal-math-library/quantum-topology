/-
Gradients and one-forms for isomorphic bundles over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence

/-!
# Gradients for isomorphic bundles

An isomorphism of two bundles over a closed orbifold of dimension three carries the connections of
one to those of the other.  The curvatures correspond as one-forms, and so do the covariant
divergences.  If the gradients of two slice terms correspond, then their derivatives do, too.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.starCurvature_carry`: the curvature.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.covDivergence_carry`: divergences.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.deriv_carry`: derivatives of gradients.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F'.IsTurn F U b)
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The curvature** as a one-form. -/
theorem starCurvature_carry (hA : F.IsConnection A) (x : N) : F'.starCurvature (h.carry A) x =
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.starCurvature A x) :=
  PiLp.ext fun i => (h.curvature_carry (hA.1.isDiffAt x) _ _).trans
    (formMap_one_apply _ (F.starCurvature A x) i).symm

/-- **The covariant divergence** of a one-form. -/
theorem covDivergence_carry (A) (ha : F.IsConnection a) (x : N) :
    F'.covDivergence (h.carry A) (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
      (U x).symm (F.covDivergence A a x) := by
  simpa only [covDivergence, formMap_one_apply] using h.divergence_add_carry A (ha.1.isDiffAt x)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- **The derivatives of gradients** which correspond. -/
theorem deriv_carry {S : SliceTerm F} {S' : SliceTerm F'} (hS : ∀ A, F.IsConnection A → ∀ x,
      S'.toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x))
    (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    S'.deriv (h.carry A) (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.deriv A a x) := by
  refine (S'.hasDerivAt_line (h.isConnection_carry.2 hA) (h.isConnection_formMap ha) x).unique ?_
  refine ((formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_line hA ha x)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  refine Eq.trans ?_ (hS _ ((hA.line ha).isConnection s) x)
  refine congrArg (S'.toFun · x) (funext fun y => ?_)
  simp [carry_apply, add_right_comm]

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
