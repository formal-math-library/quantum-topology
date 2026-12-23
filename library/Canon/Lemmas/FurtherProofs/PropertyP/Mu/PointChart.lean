/-
Local coordinates at a point of a framed four-manifold which are those of the frame to first order.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion

/-!
# Coordinates at a point

Near a point `x` of a framed four-manifold the points are `x + ξ` for small quaternions `ξ`, where
the derivative at `ξ = 0` is given by the frame.

## Main definitions

* `FurtherProofs.PropertyP.frameShift e x ξ`: the point `x + ξ`.

## Main results

* `FurtherProofs.PropertyP.hasFDerivAt_comp_frameShift`: derivatives of functions.
* `FurtherProofs.PropertyP.eventually_exists_frameShift_eq`: these are all points near `x`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {x : M}

theorem frameDifferential_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V)
    (ξ : ℍ[ℝ]) : frameDifferential e f x ξ =
      ∑ j, (Quaternion.linearIsometryEquivTuple ξ) j • frameDeriv e j f x := by
  simp [frameDifferential]

variable (e) in
/-- The point with the coordinates `ξ` at `x`. -/
def frameShift (x : M) (ξ : ℍ[ℝ]) : M :=
  (extChartAt I x).symm (extChartAt I x x + frameDifferential e (extChartAt I x) x ξ)

@[simp]
theorem frameShift_zero : frameShift e x 0 = x := by
  rw [frameShift, map_zero, add_zero, extChartAt_to_inv]

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [IsManifold I ∞ M] in
theorem eventually_target_mem_nhds : ∀ᶠ ξ in 𝓝 (0 : ℍ[ℝ]), (extChartAt I x).target ∈
    𝓝 (extChartAt I x x + frameDifferential e (extChartAt I x) x ξ) := by
  have h1 : Continuous fun ξ : ℍ[ℝ] =>
      extChartAt I x x + frameDifferential e (extChartAt I x) x ξ := by fun_prop
  refine h1.continuousAt.eventually (eventually_mem_nhds_iff.2 ?_)
  simp only [map_zero, add_zero]
  exact mem_interior_iff_mem_nhds.1
    (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (x := x)))

/-- The coordinates are smooth near the origin. -/
theorem eventually_contMDiffAt_frameShift :
    ∀ᶠ ξ in 𝓝 (0 : ℍ[ℝ]), ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e x) ξ := by
  filter_upwards [eventually_target_mem_nhds (e := e) (x := x)] with ξ hξ
  exact ((contMDiffOn_extChartAt_symm x).contMDiffAt hξ).comp ξ
    (contDiff_const.add (frameDifferential e (extChartAt I x) x).contDiff).contMDiff.contMDiffAt

/-- **The derivative of a function in these coordinates.** -/
theorem hasFDerivAt_comp_frameShift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    HasFDerivAt (fun ξ => f (frameShift e x ξ)) (frameDifferential e f x) 0 := by
  set φ := extChartAt I x with hφ
  have h0 : φ.symm (φ x) = x := extChartAt_to_inv x
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (mem_interior_iff_mem_nhds.1
      (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (x := x))))).mdifferentiableAt
        (by simp)
  obtain ⟨D, h2⟩ : ∃ D, HasFDerivAt (f ∘ φ.symm) D (φ x) :=
    ⟨_, (MDifferentiableAt.comp (φ x) (h0.symm ▸ hf) h1).differentiableAt.hasFDerivAt⟩
  have h3 : MDifferentiableAt I 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt (mem_chart_source H x)
  have h4 : ∀ j, D (frameDeriv e j φ x) = frameDeriv e j f x := fun j => by
    have h5 := (HasMFDerivAt.comp x h2.hasMFDerivAt h3.hasMFDerivAt).congr_of_eventuallyEq (f₁ := f)
      (by
        filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
        simp only [Function.comp_apply, hφ, (extChartAt I x).left_inv hy])
    exact (DFunLike.congr_fun h5.mfderiv (e j x)).symm
  have h5 : HasFDerivAt (fun ξ => φ x + frameDifferential e φ x ξ) (frameDifferential e φ x)
      (0 : ℍ[ℝ]) := (frameDifferential e φ x).hasFDerivAt.const_add _
  have h6 : φ x = φ x + frameDifferential e φ x (0 : ℍ[ℝ]) := by rw [map_zero, add_zero]
  have h7 := HasFDerivAt.comp (0 : ℍ[ℝ]) (h6 ▸ h2) h5
  refine h7.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
  rw [ContinuousLinearMap.comp_apply, frameDifferential_apply, frameDifferential_apply, map_sum]
  simp only [map_smul, h4]

omit [BoundarylessManifold I M] in
/-- The coordinates in the frame of the vectors of a chart. -/
theorem exists_frameDifferential_extChartAt_eq (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    ∃ B : ℍ[ℝ] ≃L[ℝ] E, (B : ℍ[ℝ] →L[ℝ] E) = frameDifferential e (extChartAt I x) x := by
  set D := mfderiv I 𝓘(ℝ, E) (extChartAt I x) x
  have hD : Function.Bijective D :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := I) x)).bijective
  have h1 : ∀ ξ, frameDifferential e (extChartAt I x) x ξ =
      D (∑ j, (Quaternion.linearIsometryEquivTuple ξ) j • e j x) := fun ξ => by
    rw [frameDifferential_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul D _ _).symm
  have h2 : Function.Bijective (frameDifferential e (extChartAt I x) x) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun v => ?_⟩
    · rw [h1] at hξ
      have h3 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) _
        (hD.1 (hξ.trans (map_zero D).symm))
      exact Quaternion.linearIsometryEquivTuple.map_eq_zero_iff.1 (PiLp.ext h3)
    · obtain ⟨w, rfl⟩ := hD.2 v
      refine ⟨Quaternion.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 ((he.toBasisAt (mem_univ x)).repr w)), ?_⟩
      rw [h1, LinearIsometryEquiv.apply_symm_apply]
      refine congrArg D (Eq.trans ?_ ((he.toBasisAt (mem_univ x)).sum_repr w))
      simp
  exact ⟨(LinearEquiv.ofBijective (frameDifferential e (extChartAt I x) x).toLinearMap
    h2).toContinuousLinearEquiv, rfl⟩

omit [BoundarylessManifold I M] in
/-- **All points near `x`** have small coordinates. -/
theorem eventually_exists_frameShift_eq (he : IsLocalFrameOn I E ∞ e univ) (x : M) {N : Set ℍ[ℝ]}
    (hN : N ∈ 𝓝 0) : ∀ᶠ y in 𝓝 x, ∃ ξ ∈ N, frameShift e x ξ = y := by
  obtain ⟨B, hB⟩ := exists_frameDifferential_extChartAt_eq he x
  have h1 : ContinuousAt (fun y => B.symm (extChartAt I x y - extChartAt I x x)) x :=
    B.symm.continuous.continuousAt.comp ((continuousAt_extChartAt x).sub continuousAt_const)
  filter_upwards [h1.preimage_mem_nhds (by simpa using hN), extChartAt_source_mem_nhds (I := I) x]
    with y hy hy'
  refine ⟨_, hy, ?_⟩
  rw [frameShift, ← hB, ContinuousLinearEquiv.coe_coe, B.apply_symm_apply, add_sub_cancel,
    (extChartAt I x).left_inv hy']

/-- The coordinates are injective near the origin. -/
theorem exists_injOn_frameShift (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    ∃ N ∈ 𝓝 (0 : ℍ[ℝ]), InjOn (frameShift e x) N := by
  obtain ⟨B, hB⟩ := exists_frameDifferential_extChartAt_eq he x
  refine ⟨_, eventually_target_mem_nhds (e := e) (x := x), fun ξ hξ η hη h => ?_⟩
  have h1 := (extChartAt I x).symm.injOn (mem_of_mem_nhds hξ) (mem_of_mem_nhds hη) h
  rw [add_right_inj, ← hB] at h1
  exact B.injective h1

omit [BoundarylessManifold I M] in
/-- **Changes of the coordinates** of nearby points increase distances at most by a factor. -/
theorem exists_frameShift_eq_norm_le (he : IsLocalFrameOn I E ∞ e univ) {ξ : ℍ[ℝ]}
    (h : ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e x) ξ) : ∃ C, ∀ᶠ η in 𝓝 ξ, ∃ ζ,
      frameShift e (frameShift e x ξ) ζ = frameShift e x η ∧ ‖ζ‖ ≤ C * ‖η - ξ‖ := by
  set y := frameShift e x ξ
  obtain ⟨B, hB⟩ := exists_frameDifferential_extChartAt_eq he y
  have h1 : DifferentiableAt ℝ (fun η => B.symm (extChartAt I y (frameShift e x η))) ξ :=
    B.symm.differentiableAt.comp ξ ((MDifferentiableAt.comp ξ (mdifferentiableAt_extChartAt
      (mem_chart_source H y)) (h.mdifferentiableAt (by simp))).differentiableAt)
  obtain ⟨C, -, hC⟩ := h1.hasFDerivAt.isBigO_sub.exists_nonneg
  refine ⟨C, ?_⟩
  filter_upwards [hC.bound,
    h.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) y)] with η h2 h3
  refine ⟨_, ?_, h2⟩
  rw [frameShift, ← hB, ContinuousLinearEquiv.coe_coe, map_sub, B.apply_symm_apply,
    B.apply_symm_apply, add_sub_cancel, (extChartAt I y).left_inv h3]

end FurtherProofs.PropertyP
