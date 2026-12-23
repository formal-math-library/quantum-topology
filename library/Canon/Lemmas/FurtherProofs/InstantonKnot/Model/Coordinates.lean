/-
Connections on the three-sphere in coordinates.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Developing
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Intertwiner

/-!
# Connections on the three-sphere in coordinates

A connection form on a part of the three-sphere of unit quaternions pulls back along a smooth map
`P` from a vector space to a form with values in the imaginary quaternions.  The pullback of a flat
connection is flat, and the holonomy round the image of a closed curve is the end of a solution of
the equation of parallel transport in the coordinates.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.pullForm`: the pullback.

## Main results

* `FurtherProofs.InstantonKnot.Model.isConnectionOn_pullForm`,
  `FurtherProofs.InstantonKnot.Model.formCurvature_pullForm`: smooth and flat connections.
* `FurtherProofs.InstantonKnot.Model.exists_solution_pullForm`: the holonomy.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP
open FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pullback to `F` along `P` of a connection form on the three-sphere. -/
def pullForm (A : Form) (P : F → ℍ[ℝ]) (v : F) : F →L[ℝ] ℍ[ℝ] :=
  (radialForm A (P v)).comp (fderiv ℝ P v)

variable {A : Form} {V : Set ℍ[ℝ]} {P : F → ℍ[ℝ]} {U : Set F}

/-- The radial projection carries the pullback to the cone to itself. -/
theorem radialForm_comp_fderiv {y : ℍ[ℝ]} (hy : y ≠ 0) :
    (radialForm A (‖y‖⁻¹ • y)).comp (fderiv ℝ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y) = radialForm A y := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨Q, rfl⟩ : ∃ Q, v = y * Q := ⟨y⁻¹ * v, (mul_inv_cancel_left₀ hy v).symm⟩
  have h1 : fderiv ℝ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y (y * Q) = ‖y‖⁻¹ • y * (Q - (Q.re : ℍ[ℝ])) := by
    have h2 : ⟪y, y * Q⟫ = ‖y‖ ^ 2 * Q.re := by
      have h := inner_mul_mul_left y 1 Q
      rw [mul_one] at h
      rw [h, real_inner_comm, Quaternion.inner_def, star_one, mul_one]
    have h3 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
    rw [(hasFDerivAt_inv_norm_smul hy).fderiv]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h2, smul_smul,
      inv_mul_cancel_left₀ h3]
    rw [smul_mul_assoc, mul_sub, Quaternion.mul_coe_eq_smul]
  rw [ContinuousLinearMap.comp_apply, h1, radialForm_apply, radialForm_apply]
  have h2 := norm_inv_norm_smul hy
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coframe_mul a hy, coframe_mul a (norm_ne_zero_iff.1 (by simp [h2])), h2, inv_one, one_smul,
    inner_sub_right]
  simp [Quaternion.inner_def, re_imUnit]

section

variable (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V}) (h1 : ∀ x ∈ V, ‖x‖ = 1)
  (hA : ∀ a, SmoothOn (A a) V) (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hPV : MapsTo P U V)

include h1 in
/-- The cone over a part of the sphere does not contain zero. -/
theorem ne_zero_of_mem_cone {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) : y ≠ 0 := by
  rintro rfl
  simpa using h1 _ hy

include hV h1 hA in
/-- The pullback of a smooth connection to the cone is smooth. -/
theorem contDiffAt_radialForm_of_mem {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) :
    ContDiffAt ℝ ∞ (radialForm A) y :=
  contDiffAt_radialForm hA hV (fun _ hz => ⟨ne_zero_of_mem_cone h1 hz, hz⟩) hy

include h1 in
/-- A part of the sphere lies in the cone over it. -/
theorem mem_cone {x : ℍ[ℝ]} (hx : x ∈ V) : ‖x‖⁻¹ • x ∈ V := by
  rwa [h1 x hx, inv_one, one_smul]

include hV h1 hA hU hP hPV in
/-- The pullback of a smooth connection is a smooth connection. -/
theorem isConnectionOn_pullForm (hre : ∀ a, ∀ x ∈ V, (A a x).re = 0) :
    IsConnectionOn (pullForm A P) U := by
  refine ⟨fun v hv => ?_, fun v w hv => re_radialForm hre (mem_cone h1 (hPV hv)) _⟩
  have h := hP.contDiffAt (hU.mem_nhds hv)
  exact (((contDiffAt_radialForm_of_mem hV h1 hA (mem_cone h1 (hPV hv))).comp v h).clm_comp
    (h.fderiv_right le_rfl)).contDiffWithinAt

include hV h1 hA hU hP hPV in
/-- The pullback of a flat connection is flat. -/
theorem formCurvature_pullForm (hflat : ∀ a, ∀ x ∈ V, curvatureForm A a x = 0) {v : F}
    (hv : v ∈ U) (w w' : F) : formCurvature (pullForm A P) v w w' = 0 := by
  have hy := mem_cone h1 (hPV hv)
  rw [formCurvature_comp (α' := pullForm A P)
    ((contDiffAt_radialForm_of_mem hV h1 hA hy).differentiableAt (by simp))
    ((hP.contDiffAt (hU.mem_nhds hv)).of_le (WithTop.coe_le_coe.2 le_top))
    (.of_forall fun _ => rfl), formCurvature, radialForm_flat hA hflat hV
    (fun _ hz => ⟨ne_zero_of_mem_cone h1 hz, hz⟩) hy, Ring.lie_def]
  abel

end

/-- Along a curve the pullback is the value of the connection on the velocity of the image. -/
theorem pullForm_curve (A : Form) {ℓ : ℝ → F} {ℓ' : F} {t : ℝ} (hℓ : HasDerivAt ℓ ℓ' t)
    (hP : DifferentiableAt ℝ P (ℓ t)) (h : ‖P (ℓ t)‖ = 1) :
    pullForm A P (ℓ t) ℓ' = alongCurve A (P ∘ ℓ) t := by
  rw [alongCurve_eq_radialForm A (P ∘ ℓ) h, (hP.hasFDerivAt.comp_hasDerivAt t hℓ).deriv]
  rfl

/-- Intertwiners in other coordinates. -/
theorem _root_.FurtherProofs.PropertyP.IsIntertwiner.comp {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {α β : F → F →L[ℝ] ℍ[ℝ]} {α' β' : F' → F' →L[ℝ] ℍ[ℝ]} {u : F → ℍ[ℝ]}
    {W : Set F'} {φ : F' → F} (hu : IsIntertwiner α β U u) (hU : IsOpen U) (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) (hWU : MapsTo φ W U)
    (hα : ∀ x ∈ W, α' x = (α (φ x)).comp (fderiv ℝ φ x))
    (hβ : ∀ x ∈ W, β' x = (β (φ x)).comp (fderiv ℝ φ x)) : IsIntertwiner α' β' W (u ∘ φ) := by
  refine ⟨hu.contDiffOn.comp hφ hWU, fun x w hx => ?_⟩
  rw [fderiv_comp x ((hu.contDiffOn.contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt (by simp))
    ((hφ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    hu.fderiv_eq _ _ (hWU hx), hα x hx, hβ x hx]
  rfl

/-- The holonomy round the image of a closed curve is the end of a solution of the equation of
parallel transport in the coordinates. -/
theorem exists_solution_pullForm (hα : IsConnectionOn (pullForm A P) U)
    {ℓ : ℝ → F} (hℓ : ContDiff ℝ ∞ ℓ) (hℓU : ∀ t, ℓ t ∈ U)
    (hP : ∀ t, DifferentiableAt ℝ P (ℓ t)) (h1 : ∀ t, ‖P (ℓ t)‖ = 1) :
    ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧
      (∀ t, HasDerivAt u (-(pullForm A P (ℓ t) (deriv ℓ t)) * u t) t) ∧
        holonomyAround A (P ∘ ℓ) = u (2 * Real.pi) := by
  have hd : ∀ t, HasDerivAt ℓ (deriv ℓ t) t := fun t =>
    ((hℓ.differentiable (by simp)) t).hasDerivAt
  have hc : Continuous fun t => -(pullForm A P (ℓ t) (deriv ℓ t)) :=
    ((hα.contDiffOn.continuousOn.comp_continuous hℓ.continuous hℓU).clm_apply
      (hℓ.continuous_deriv (by simp))).neg
  obtain ⟨u, hu0, hu⟩ := LinearEquationLine.exists_solution hc
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have he : ∀ t, pullForm A P (ℓ t) (deriv ℓ t) = alongCurve A (P ∘ ℓ) t := fun t =>
    pullForm_curve A (hd t) (hP t) (h1 t)
  refine ⟨u, hu0, hu, holonomyAround_eq_of_solution (K := K) (fun t ht => ?_) hu0 fun t => ?_⟩
  · rw [← he, ← norm_neg]
    exact hK t (Ico_subset_Icc_self ht)
  · rw [← he]
    exact hu t

end FurtherProofs.InstantonKnot.Model
