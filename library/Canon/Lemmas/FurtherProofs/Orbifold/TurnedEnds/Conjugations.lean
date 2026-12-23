/-
Automorphisms of bundles which are conjugations by a section.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Conjugations by sections

An automorphism of a bundle of quaternion algebras over an orbifold is the conjugation by a smooth
section of unit length near a point.  Then it carries each connection to the transform by this
section there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_eq_gaugeTransform`
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {u : X → ℍ[ℝ]} {x : X}

/-- **Conjugations by a smooth section** carry connections to their transforms by it. -/
theorem IsTurn.carry_eq_gaugeTransform (h : F.IsTurn F U b)
    (hu : ∀ᶠ y in 𝓝 x, F.IsSmoothAt u y ∧ ‖u y‖ = 1 ∧ ∀ q, U y q = u y * q * (u y)⁻¹) :
    h.carry A x = F.gaugeTransform u A x := by
  have hU {y : X} (hy : F.IsSmoothAt u y ∧ ‖u y‖ = 1 ∧ ∀ q, U y q = u y * q * (u y)⁻¹) (q : ℍ[ℝ]) :
      u y ≠ 0 ∧ (U y).symm q = (u y)⁻¹ * q * u y := by
    have h0 : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hy.2.1])
    refine ⟨h0, (U y).injective ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply, hy.2.2]
    simp [mul_assoc, h0]
  have h1 {y : X} (hy : ∀ᶠ z in 𝓝 y, F.IsSmoothAt u z ∧ ‖u z‖ = 1 ∧
      ∀ q, U z q = u z * q * (u z)⁻¹) (hr : lift y ∈ (regular : Set (Cover I X))) :
      b y = F.gaugeTransform u 0 y := by
    obtain ⟨hs, hn, -⟩ := hy.self_of_nhds
    have h0 := (hU hy.self_of_nhds 0).1
    refine PiLp.ext fun i => sub_eq_zero.1
      (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
    · rw [Quaternion.re_sub, h.isBundleMap.re_eq_zero, (isConnection_zero.isSmoothAt_gaugeTransform
        (hy.mono fun z hz => ⟨hz.1, hz.2.1⟩)).2, sub_zero]
    obtain ⟨φ, hφ, h3⟩ := F.exists_read_eventuallyEq hr (T.cover.mem_source_index _)
      (F.cover.turn (T.cover.index (lift y)) (lift y) (U y v))
    have h4 : φ y = U y v := by
      have h5 := (F.cover.turn _ _).injective h3.self_of_nhds
      rwa [Function.comp_apply, proj_lift] at h5
    have h5 : F.deriv i (fun z => (U z).symm (φ z)) y =
        (U y).symm (F.deriv i φ y) - ⁅b y i, (U y).symm (φ y)⁆ := by
      refine (h.isBundleMap.deriv_comp i (mem_univ y) (hφ.isDiffAt y)).trans ?_
      simp [Matrix.one_apply]
    have h6 := (isSmoothAt_inv hs h0).isDiffAt
    have h7 : (U y).symm (φ y) = v := by rw [h4, LinearIsometryEquiv.symm_apply_apply]
    have h8 : (u y)⁻¹ * φ y = v * (u y)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h0, ← (hU hy.self_of_nhds _).2, h7]
    rw [MetricBundle.deriv_congr_of_eventuallyEq (hy.mono fun z hz => (hU hz _).2),
      deriv_mul (isDiffAt_mul h6 (hφ.isDiffAt y)) hs.isDiffAt, deriv_mul h6 (hφ.isDiffAt y),
      deriv_inv hs h0, h7, (hU hy.self_of_nhds _).2, h8] at h5
    have h9 : F.gaugeTransform u 0 y i = (u y)⁻¹ * F.deriv i u y := by
      simp [gaugeTransform_apply]
    have h10 : (u y)⁻¹ * F.deriv i u y * (u y)⁻¹ * φ y * u y = (u y)⁻¹ * F.deriv i u y * v := by
      rw [mul_assoc _ _ (φ y), h8, mul_assoc, inv_mul_cancel_right₀ h0]
    have h11 := (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) h5.symm)
    rw [Ring.lie_def] at h11
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h11, h9, ← h10]
    noncomm_ring
  have h2 : b x = F.gaugeTransform u 0 x := by
    have h3 := eq_of_eventually_regular (h.isBundleMap.isSmoothAt_shift (mem_univ x)).continuousAt
      (isConnection_zero.isSmoothAt_gaugeTransform
        (hu.mono fun z hz => ⟨hz.1, hz.2.1⟩)).1.continuousAt ?_
    · have h4 := (F.forms.cover.turn _ _).injective h3
      rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h4
    · filter_upwards [eventually_lift hu.eventually_nhds] with z hz hr
      exact congrArg (F.forms.cover.turn _ z) (h1 hz (lift_mem_regular_iff.2 hr))
  refine PiLp.ext fun i => ?_
  rw [h.carry_apply, h2, PiLp.add_apply, formMap_one_apply, gaugeTransform_apply,
    gaugeTransform_apply]
  simp [(hU hu.self_of_nhds _).2]

end FurtherProofs.Orbifold.QuaternionBundle
