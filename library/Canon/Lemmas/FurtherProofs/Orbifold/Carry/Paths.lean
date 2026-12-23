/-
Paths of connections for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderFibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives

/-!
# Paths of connections for isomorphic bundles

An isomorphism of two bundles over an orbifold carries the paths of connections of one to those of
the other.  The velocities correspond, and so do the covariant derivatives of the sections with
imaginary values.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_carry_eq`: the paths.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.pathVelocity_carry`: their velocities.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.covForm_carry_eq`: the covariant derivatives.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply pathVelocity
  re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {F F' : QuaternionBundle T}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsTurn F U b)

/-- The velocities of paths of connections correspond. -/
theorem pathVelocity_carry {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.IsConnectionPath a)
    (t : ℝ) (x : N) : pathVelocity (fun t => h.carry (a t)) t x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (pathVelocity a t x) :=
  (((formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
    (MetricBundle.hasDerivAt_cylinder (ha.isSmooth.isDiffAt
      (t, x))).differentiableAt.hasDerivAt).add_const (b x)).deriv

variable [I.Boundaryless]

/-- **Paths of connections** come from such paths. -/
theorem exists_carry_eq {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F'.IsConnectionPath a) :
    ∃ a', F.IsConnectionPath a' ∧ (fun t => h.carry (a' t)) = a := by
  refine ⟨_, h.symm.isBundleMap.isConnectionPath rfl ha, funext fun t => funext fun x => ?_⟩
  rw [h.carry_apply]
  simp [formMap_formMap]

include h in
/-- Sections with imaginary values and compact support. -/
theorem isTest_symm_apply {ξ : N → ℍ[ℝ]} (hξ : F.IsTest ξ) : F'.IsTest fun x => (U x).symm (ξ x) :=
  ⟨MetricBundle.isSmooth_iff.2 fun x =>
    h.isBundleMap.isSmoothAt_comp (x := x) trivial (hξ.isSmooth.isSmoothAt _),
    hξ.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0]), fun x => by
      rw [re_apply_of_map_mul (h.symm_mul x), hξ.re_eq_zero]⟩

/-- **The covariant derivatives** of such sections. -/
theorem covForm_carry_eq {ξ : N → ℍ[ℝ]} (hξ : F.IsTest ξ) (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F'.covForm (h.carry A) (fun x => (U x).symm (ξ x)) = fun x =>
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.covForm A ξ x) :=
  funext fun x => PiLp.ext fun i =>
    (h.covForm_carry A (hξ.isSmooth.isDiffAt x) i).trans (formMap_one_apply _ _ i).symm

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
