/-
Connections along the circles of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm

/-!
# Connections along the circles of a flat tube

The circles parallel to the axis of a flat tube have a constant multiple of a gauge vector as their
velocity, so a connection along them is a smooth function with imaginary values.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.holonomy_map`: the holonomy, from any first coordinate.
* `FurtherProofs.InstantonKnot.FlatTube.alongCurve_eq`,
  `FurtherProofs.InstantonKnot.FlatTube.isImaginaryPath_alongCurve`: a connection along a circle.
* `FurtherProofs.InstantonKnot.FlatTube.norm_read_mul_holonomy_sub_le`: a section commutes with
  the holonomies of two connections up to the integral of its defect.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The coefficients of the vectors of a gauge. -/
theorem MetricFrame.coeff_gauge_apply {n : ℕ} (T : MetricFrame I M n) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i j : Fin n) : T.coeff j x (T.gauge k i x) = T.turn k x i j := by
  have h1 : (T.turn k x).mulVec (fun m => T.coeff m x (T.gauge k i x)) = Pi.single i 1 := by
    funext l
    exact (T.coeff_gauge hk l (T.gauge k i x)).symm.trans
      (((T.isLocalFrameOn_gauge k).coeff_self hk l i).trans (by simp [Pi.single_apply, eq_comm]))
  have h2 := congrArg (T.turn k x).transpose.mulVec h1
  rw [Matrix.mulVec_mulVec, T.transpose_mul_turn, Matrix.one_mulVec] at h2
  simpa using congrFun h2 j

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {f : M → ℍ[ℝ]}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The holonomy around a circle, from any first coordinate. -/
theorem holonomy_map (hv : v ∈ tubeDomain σ ρ) : U.holonomy F A (U.map v) =
    PropertyP.transport (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) ℓ := by
  obtain ⟨-, -, h2, n, h1⟩ := U.coord_map hv
  rw [holonomy, h1, h2]
  have h (s : ℝ) : U.map (v.1 + n * ℓ + s, v.2) = U.map (v.1 + s, v.2) := by
    rw [add_right_comm]
    exact U.map_add_period (v := (v.1 + s, v.2)) hv n
  simp only [h]

/-- The circle through a point. -/
theorem contMDiff_circle (hv : v ∈ tubeDomain σ ρ) :
    ContMDiff 𝓘(ℝ) I ∞ fun s => U.map (v.1 + s, v.2) := fun s =>
  (U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds
    (x := (v.1 + s, v.2)) hv)).comp s
      ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff.contMDiffAt

/-- The velocity of the circles. -/
theorem mfderiv_circle (hv : v ∈ tubeDomain σ ρ) (s : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s => U.map (v.1 + s, v.2)) s (1 : ℝ) =
      c • T.gauge U.gauge 0 (U.map (v.1 + s, v.2)) := by
  have h1 : HasFDerivAt (fun s : ℝ => (v.1 + s, v.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) s :=
    ((hasFDerivAt_id s).const_add v.1).prodMk (hasFDerivAt_const v.2 s)
  have h2 := ((U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds
    (x := (v.1 + s, v.2)) hv)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1.hasMFDerivAt
  refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace I (U.map (v.1 + s, v.2)) => L 1)
    h2.mfderiv).trans ?_
  exact U.mfderiv_map (v := (v.1 + s, v.2)) 0 hv

theorem coeff_velocity (hv : v ∈ tubeDomain σ ρ) (s : ℝ) (i : Fin 4) :
    T.coeff i (U.map (v.1 + s, v.2)) (mfderiv 𝓘(ℝ) I (fun s => U.map (v.1 + s, v.2)) s (1 : ℝ)) =
      c * T.turn U.gauge (U.map (v.1 + s, v.2)) 0 i := by
  rw [U.mfderiv_circle hv, map_smul, T.coeff_gauge_apply (U.map_mem (v := (v.1 + s, v.2)) hv),
    smul_eq_mul]

variable [CompleteSpace E]

/-- A connection along a circle. -/
theorem alongCurve_eq (hv : v ∈ tubeDomain σ ρ) (s : ℝ) :
    F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s =
      c • (F.forms.read U.gauge A (U.map (v.1 + s, v.2)) 0 +
        ∑ j, T.turn U.gauge (U.map (v.1 + s, v.2)) 0 j •
          F.potential U.gauge j (U.map (v.1 + s, v.2))) := by
  rw [QuaternionBundle.alongCurve, MetricBundle.read, MetricBundle.forms_turn_apply,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [U.coeff_velocity hv, mul_smul, smul_add, add_comm]

/-- The derivative of a section along a circle. -/
theorem hasDerivAt_read (hv : v ∈ tubeDomain σ ρ) (hf : F.IsSmooth f)
    (A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (s : ℝ) :
    HasDerivAt (fun s => F.read U.gauge f (U.map (v.1 + s, v.2)))
      (c • F.forms.read U.gauge (F.defect A B f) (U.map (v.1 + s, v.2)) 0 -
        F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s *
          F.read U.gauge f (U.map (v.1 + s, v.2)) +
        F.read U.gauge f (U.map (v.1 + s, v.2)) *
          F.alongCurve U.gauge B (fun s => U.map (v.1 + s, v.2)) s) s := by
  have hx := U.map_mem (v := (v.1 + s, v.2)) hv
  have h0 := ((hf.contMDiffAt hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    ((U.contMDiff_circle hv).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ])
    (fun s => F.read U.gauge f (U.map (v.1 + s, v.2))) _ s := h0.hasFDerivAt
  refine h1.hasDerivAt.congr_deriv ?_
  have h2 := U.coeff_velocity hv s
  set x := U.map (v.1 + s, v.2)
  set w := mfderiv 𝓘(ℝ) I (fun s => U.map (v.1 + s, v.2)) s (1 : ℝ)
  have h3 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read U.gauge f) x w =
      ∑ i, T.coeff i x w • frameDeriv T.frame i (F.read U.gauge f) x := by
    conv_lhs => rw [← T.sum_coeff_smul x w]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  refine h3.trans (Eq.trans (α := ℍ[ℝ]) ?_ rfl)
  have h4 : F.forms.read U.gauge (F.defect A B f) x 0 =
      ∑ i, T.turn U.gauge x 0 i • F.turn U.gauge x (F.defect A B f x i) :=
    F.forms_turn_apply U.gauge x _ 0
  rw [h4, Finset.smul_sum, QuaternionBundle.alongCurve, QuaternionBundle.alongCurve,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 := MetricBundle.turn_deriv hx (hf.isDiffAt x) i
  rw [← mul_smul, ← h2, QuaternionBundle.defect_apply, map_sub, map_add, F.turn_mul, F.turn_mul,
    h5, F.form_apply, Ring.lie_def]
  simp only [MetricBundle.read, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  abel

/-- A connection along a circle is smooth, with imaginary values. -/
theorem isImaginaryPath_alongCurve (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) :
    PropertyP.IsImaginaryPath (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) := by
  refine ⟨?_, fun s => ?_⟩
  · have h1 : ContinuousOn (fun x => F.forms.read U.gauge A x 0 +
        ∑ j, T.turn U.gauge x 0 j • F.potential U.gauge j x) (T.source U.gauge) :=
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hA.1 U.gauge).continuousOn).add
        (F.contMDiffOn_potential U.gauge 0).continuousOn
    rw [show F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) = _ from
      funext (U.alongCurve_eq hv)]
    exact (h1.comp_continuous (U.contMDiff_circle hv).continuous fun s =>
      U.map_mem (v := (v.1 + s, v.2)) hv).const_smul c
  · rw [QuaternionBundle.alongCurve]
    have h (a : Fin 4 → ℍ[ℝ]) (h : ∀ i, (a i).re = 0) : (∑ i, a i).re = 0 := by
      simp [Fin.sum_univ_four, h]
    exact h _ fun i => by simp [hA.2]

theorem norm_holonomy (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) :
    ‖U.holonomy F A (U.map v)‖ = 1 := by
  rw [U.holonomy_map hv, (U.isImaginaryPath_alongCurve hv hA).norm_transport]

variable [FiniteDimensional ℝ E]

/-- **A section commutes with the holonomies of two connections** up to the integral of its defect
along the circle. -/
theorem norm_read_mul_holonomy_sub_le (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (hv : v ∈ tubeDomain σ ρ)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hf : F.IsSmooth f) :
    ‖F.read U.gauge f (U.map v) * U.holonomy F B (U.map v) -
        U.holonomy F A (U.map v) * F.read U.gauge f (U.map v)‖ ≤
      c * ∫ s in (0 : ℝ)..ℓ, ‖F.defect A B f (U.map (v.1 + s, v.2))‖ := by
  have hα := U.isImaginaryPath_alongCurve hv hA
  have hβ := U.isImaginaryPath_alongCurve hv hB
  rw [U.holonomy_map hv, U.holonomy_map hv]
  set α := F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)
  set β := F.alongCurve U.gauge B fun s => U.map (v.1 + s, v.2)
  have hd := F.isSmooth_defect hA.1 hB.1 hf
  let D (s : ℝ) : ℍ[ℝ] := F.forms.read U.gauge (F.defect A B f) (U.map (v.1 + s, v.2)) 0
  have hD : Continuous D := ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
    (hd U.gauge).continuousOn).comp_continuous (U.contMDiff_circle hv).continuous fun s =>
      U.map_mem (v := (v.1 + s, v.2)) hv
  have hD1 (s : ℝ) : ‖D s‖ ≤ ‖F.defect A B f (U.map (v.1 + s, v.2))‖ :=
    (PiLp.norm_apply_le _ 0).trans_eq ((F.forms.turn U.gauge _).norm_map _)
  let q (s : ℝ) : ℍ[ℝ] := F.read U.gauge f (U.map (v.1 + s, v.2))
  have hq (s : ℝ) : HasDerivAt q (c • D s - α s * q s + q s * β s) s :=
    U.hasDerivAt_read hv hf A B s
  have h1 (s : ℝ) : HasDerivAt
      (fun s => star (PropertyP.transport α s) * q s * PropertyP.transport β s)
      (c • (star (PropertyP.transport α s) * D s * PropertyP.transport β s)) s := by
    refine (((hα.hasDerivAt_star_transport s).mul (hq s)).mul
      (PropertyP.hasDerivAt_transport hβ.continuous s)).congr_deriv ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, Pi.mul_apply]
    noncomm_ring
  have h2 : Continuous fun s => c • (star (PropertyP.transport α s) * D s *
      PropertyP.transport β s) :=
    (((PropertyP.conjugation.continuous.comp (PropertyP.continuous_transport hα.continuous)).mul
      hD).mul (PropertyP.continuous_transport hβ.continuous)).const_smul c
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ) (fun s _ => h1 s)
    (h2.intervalIntegrable _ _)
  have h4 : U.map (v.1 + ℓ, v.2) = U.map v := by simpa using U.map_add_period hv 1
  simp only [q] at h3
  rw [h4, add_zero, PropertyP.transport_zero hα.continuous, PropertyP.transport_zero hβ.continuous,
    star_one, one_mul, mul_one] at h3
  have h5 : F.read U.gauge f (U.map v) * PropertyP.transport β ℓ -
      PropertyP.transport α ℓ * F.read U.gauge f (U.map v) = PropertyP.transport α ℓ *
        ∫ s in (0 : ℝ)..ℓ, c • (star (PropertyP.transport α s) * D s *
          PropertyP.transport β s) := by
    rw [h3, mul_sub, ← mul_assoc, ← mul_assoc, hα.transport_mul_star, one_mul]
  rw [h5, norm_mul, hα.norm_transport, one_mul, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hℓ).trans
    (intervalIntegral.integral_mono_on hℓ (h2.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hd.continuous_norm.comp
        (U.contMDiff_circle hv).continuous)).intervalIntegrable _ _) fun s _ => ?_)
  rw [norm_smul, norm_mul, norm_mul, Quaternion.norm_star, hα.norm_transport, hβ.norm_transport,
    one_mul, mul_one, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hD1 s) hc

/-- **A section commutes with the holonomies of two connections** up to the integral of its defect,
with values in the extended reals. -/
theorem enorm_read_mul_holonomy_sub_le (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (hv : v ∈ tubeDomain σ ρ)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hf : F.IsSmooth f) :
    ‖F.read U.gauge f (U.map v) * U.holonomy F B (U.map v) -
        U.holonomy F A (U.map v) * F.read U.gauge f (U.map v)‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ s in Icc 0 ℓ, ‖F.defect A B f (U.map (v.1 + s, v.2))‖ₑ := by
  have h1 : Continuous fun s => ‖F.defect A B f (U.map (v.1 + s, v.2))‖ :=
    (F.isSmooth_defect hA.1 hB.1 hf).continuous_norm.comp (U.contMDiff_circle hv).continuous
  have h2 := ENNReal.ofReal_le_ofReal (U.norm_read_mul_holonomy_sub_le hc hℓ hv hA hB hf)
  rw [intervalIntegral.integral_of_le hℓ, ← integral_Icc_eq_integral_Ioc, ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal h1.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ => norm_nonneg _)] at h2
  simpa only [ofReal_norm] using h2

end FlatTube

end FurtherProofs.InstantonKnot
