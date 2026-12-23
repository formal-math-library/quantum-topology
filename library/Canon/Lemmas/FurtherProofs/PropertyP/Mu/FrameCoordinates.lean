/-
The coordinates of points near a point of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart

/-!
# The coordinates of points

The coordinates of a point `y` near `x` are the quaternion `ξ` with `y = x + ξ`.

## Main definition

* `FurtherProofs.PropertyP.frameCoordinates e x y`.

## Main results

* `FurtherProofs.PropertyP.frameShift_frameCoordinates`: the inverse.
* `FurtherProofs.PropertyP.tendsto_frameDifferential_frameCoordinates`: their derivative.
* `FurtherProofs.PropertyP.eventually_frameDifferential_eq_comp`: derivatives of functions.
* `FurtherProofs.PropertyP.exists_hasFDerivAt_frameCoordinates`: changes of the coordinates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {x y : M}

variable (e) in
/-- The coordinates at `x` of the point `y`. -/
def frameCoordinates (x y : M) : ℍ[ℝ] :=
  (frameDifferential e (extChartAt I x) x).inverse (extChartAt I x y - extChartAt I x x)

@[simp]
theorem frameCoordinates_self : frameCoordinates e x x = 0 := by
  rw [frameCoordinates, sub_self, map_zero]

variable [IsManifold I ∞ M]

theorem contMDiffOn_frameCoordinates (x : M) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameCoordinates e x) (chartAt H x).source :=
  (frameDifferential e (extChartAt I x) x).inverse.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (x := x)).sub contMDiffOn_const)

/-- Derivatives of functions in the coordinates of a frame are continuous. -/
theorem continuousOn_frameDifferential (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn I 𝓘(ℝ, V) 1 f O) : ContinuousOn (frameDifferential e f) O := by
  have h1 : ∀ j, ContinuousOn (frameDeriv e j f) O := fun j => by
    have h2 := (hf.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).comp
      (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous.continuousOn fun y hy => hy
    have h3 := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, V)).continuous).comp_continuousOn h2
    refine h3.congr fun y hy => ?_
    exact DFunLike.congr_fun (mfderivWithin_of_isOpen hO hy).symm (e j y)
  exact continuousOn_finsetSum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] V _).continuous.comp_continuousOn (h1 j)

variable (he : IsLocalFrameOn I E ∞ e univ)

include he

/-- **The coordinates are inverse** to the points. -/
theorem frameShift_frameCoordinates (hy : y ∈ (chartAt H x).source) :
    frameShift e x (frameCoordinates e x y) = y := by
  obtain ⟨B, hB⟩ := exists_frameDifferential_extChartAt_eq he x
  rw [frameShift, frameCoordinates, ← hB, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, B.apply_symm_apply,
    add_sub_cancel, (extChartAt I x).left_inv (by rwa [extChartAt_source])]

/-- The points are inverse to the coordinates. -/
theorem eventually_frameCoordinates_frameShift [BoundarylessManifold I M] (x : M) :
    ∀ᶠ ξ in 𝓝 (0 : ℍ[ℝ]), frameCoordinates e x (frameShift e x ξ) = ξ := by
  obtain ⟨B, hB⟩ := exists_frameDifferential_extChartAt_eq he x
  filter_upwards [eventually_target_mem_nhds (e := e) (x := x)] with ξ hξ
  rw [frameShift, frameCoordinates, (extChartAt I x).right_inv (mem_of_mem_nhds hξ),
    add_sub_cancel_left, ← hB, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, B.symm_apply_apply]

variable [BoundarylessManifold I M]

/-- The derivative of the coordinates at the point itself. -/
theorem frameDifferential_frameCoordinates (x : M) :
    frameDifferential e (frameCoordinates e x) x = .id ℝ ℍ[ℝ] :=
  (hasFDerivAt_comp_frameShift (((contMDiffOn_frameCoordinates (e := e) x).contMDiffAt
    ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))).mdifferentiableAt
      (by simp))).unique ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
        (eventually_frameCoordinates_frameShift he x))

/-- **The derivative of the coordinates** at nearby points tends to the identity. -/
theorem tendsto_frameDifferential_frameCoordinates (x : M) :
    Tendsto (frameDifferential e (frameCoordinates e x)) (𝓝 x) (𝓝 (.id ℝ ℍ[ℝ])) := by
  have h := (continuousOn_frameDifferential he (chartAt H x).open_source
    ((contMDiffOn_frameCoordinates (e := e) x).of_le (m := 1) (by simp))).continuousAt
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  rwa [ContinuousAt, frameDifferential_frameCoordinates he] at h

omit he in
/-- The coordinates are smooth at the points near `x`. -/
theorem eventually_contMDiffAt_frameShift_frameCoordinates (x : M) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e x) (frameCoordinates e x y) := by
  have h1 : Tendsto (frameCoordinates e x) (𝓝 x) (𝓝 0) := by
    simpa [ContinuousAt] using ((contMDiffOn_frameCoordinates (e := e) x).contMDiffAt
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))).continuousAt
  exact h1.eventually eventually_contMDiffAt_frameShift

/-- **The derivative of a function** at nearby points. -/
theorem eventually_frameDifferential_eq_comp (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V),
      MDifferentiableAt I 𝓘(ℝ, V) f y → frameDifferential e f y =
        fderiv ℝ (fun ξ => f (frameShift e x ξ)) (frameCoordinates e x y) ∘L
          frameDifferential e (frameCoordinates e x) y := by
  filter_upwards [eventually_contMDiffAt_frameShift_frameCoordinates (e := e) x,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy' hy V _ _ f hf
  have h0 := frameShift_frameCoordinates he hy
  have h1 : DifferentiableAt ℝ (fun ξ => f (frameShift e x ξ)) (frameCoordinates e x y) :=
    (MDifferentiableAt.comp (frameCoordinates e x y) (h0.symm ▸ hf)
      (hy'.mdifferentiableAt (by simp))).differentiableAt
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameCoordinates e x) y :=
    ((contMDiffOn_frameCoordinates x).contMDiffAt
      ((chartAt H x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h3 : f =ᶠ[𝓝 y] (fun ξ => f (frameShift e x ξ)) ∘ frameCoordinates e x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hy] with z hz
    rw [Function.comp_apply, frameShift_frameCoordinates he hz]
  have h4 : ∀ j, frameDeriv e j f y = fderiv ℝ (fun ξ => f (frameShift e x ξ))
      (frameCoordinates e x y) (frameDeriv e j (frameCoordinates e x) y) := fun j =>
    DFunLike.congr_fun ((h1.hasFDerivAt.hasMFDerivAt.comp y
      h2.hasMFDerivAt).congr_of_eventuallyEq h3).mfderiv (e j y)
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [ContinuousLinearMap.comp_apply, frameDifferential_apply, frameDifferential_apply, map_sum]
  simp only [map_smul, h4]

/-- **Changes of the coordinates** between nearby points have derivatives close to the identity. -/
theorem exists_hasFDerivAt_frameCoordinates (x : M) :
    ∃ T : ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ], Tendsto T (𝓝 0) (𝓝 (.id ℝ ℍ[ℝ])) ∧ ∀ᶠ ξ in 𝓝 0,
      HasFDerivAt (fun η => frameCoordinates e (frameShift e x ξ) (frameShift e x η)) (T ξ) ξ := by
  have h0 : Tendsto (frameShift e x) (𝓝 0) (𝓝 x) := by
    have h := (eventually_contMDiffAt_frameShift (e := e) (x := x)).self_of_nhds.continuousAt
    rwa [ContinuousAt, frameShift_zero] at h
  have h1 := (tendsto_frameDifferential_frameCoordinates he x).comp h0
  refine ⟨fun ξ => (frameDifferential e (frameCoordinates e x) (frameShift e x ξ)).inverse, ?_, ?_⟩
  · have h2 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (.refl ℝ ℍ[ℝ])).continuousAt.tendsto
    rw [ContinuousLinearMap.inverse_equiv] at h2
    exact h2.comp h1
  have hinv : ∀ᶠ ξ in 𝓝 0,
      (frameDifferential e (frameCoordinates e x) (frameShift e x ξ)).IsInvertible :=
    h1.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨.refl ℝ ℍ[ℝ], rfl⟩)
  filter_upwards [hinv, h0.eventually (eventually_frameDifferential_eq_comp he x),
    eventually_frameCoordinates_frameShift he x,
    eventually_contMDiffAt_frameShift (e := e) (x := x)] with ξ h2 h3 h4 h5
  set y := frameShift e x ξ
  have h6 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameCoordinates e y) y :=
    ((contMDiffOn_frameCoordinates (e := e) y).contMDiffAt
      ((chartAt H y).open_source.mem_nhds (mem_chart_source H y))).mdifferentiableAt (by simp)
  have h7 := (MDifferentiableAt.comp ξ h6 (h5.mdifferentiableAt (by simp))).differentiableAt
  have h8 := h3 ℍ[ℝ] _ h6
  rw [frameDifferential_frameCoordinates he, h4] at h8
  refine h7.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h9 := DFunLike.congr_fun h8
    ((frameDifferential e (frameCoordinates e x) y).inverse v)
  rw [ContinuousLinearMap.comp_apply, h2.self_apply_inverse] at h9
  exact h9.symm

/-- **The derivative of a function** along a curve through a nearby point. -/
theorem eventually_hasDerivAt_frameShift (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V) (ξ : ℍ[ℝ]),
      MDifferentiableAt I 𝓘(ℝ, V) f y → HasDerivAt (fun s : ℝ => f (frameShift e x
        (frameCoordinates e x y + s • frameDifferential e (frameCoordinates e x) y ξ)))
          (frameDifferential e f y ξ) 0 := by
  filter_upwards [eventually_contMDiffAt_frameShift_frameCoordinates (e := e) x,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    eventually_frameDifferential_eq_comp he x] with y h1 h2 h3 V _ _ f ξ hf
  have h4 : HasFDerivAt (fun ξ => f (frameShift e x ξ))
      (fderiv ℝ (fun ξ => f (frameShift e x ξ)) (frameCoordinates e x y))
        (frameCoordinates e x y) :=
    (MDifferentiableAt.comp (frameCoordinates e x y)
      ((frameShift_frameCoordinates he h2).symm ▸ hf)
        (h1.mdifferentiableAt (by simp))).differentiableAt.hasFDerivAt
  have h5 := ((hasDerivAt_id (0 : ℝ)).smul_const
    (frameDifferential e (frameCoordinates e x) y ξ)).const_add (frameCoordinates e x y)
  rw [one_smul] at h5
  rw [h3 V f hf]
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h4) h5

end FurtherProofs.PropertyP
