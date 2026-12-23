/-
Gradient lines of the perturbed Chern-Simons function on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl

/-!
# Gradient lines

On the cylinder over a closed three-manifold a connection without component in the direction of the
time is a path of connections on the slices.  It solves the perturbed equation of anti-self-duality
if and only if the path runs against the gradient of the perturbed Chern-Simons function.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceTerm.gradient`: the gradient.
* `FurtherProofs.InstantonKnot.SliceTerm.IsFlowLine`: gradient lines.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.isSmooth_curvature`: the curvature is
  a smooth form with two indices.
* `FurtherProofs.InstantonKnot.SliceTerm.gradient_gaugeTransform`: the gradient at a transform.
* `FurtherProofs.InstantonKnot.SliceTerm.isFlowLine_timeSlice`: solutions on the cylinder.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- **The curvature** of a connection is a smooth form with two indices. -/
theorem QuaternionBundle.IsConnection.isSmooth_curvature {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    F.forms.forms.IsSmooth fun x =>
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.curvature A i j x := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  set k := T.index x
  have hx : x ∈ T.source k := T.mem_source_index x
  refine (MetricBundle.isSmoothAt_iff hx).2 ((contMDiffAt_subtype_iff (U := T.piece k)
    (x := ⟨x, hx⟩)).1 ?_)
  have h (y : T.piece k) : F.forms.forms.read k (fun x =>
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.curvature A i j x) y =
        WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
          PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j y := by
    refine PiLp.ext fun i => PiLp.ext fun j =>
      Eq.trans ?_ (QuaternionBundle.sum_turn_curvature (hA.1.isDiffAt y.1) i j)
    simp only [MetricBundle.read, MetricBundle.forms_turn_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, Finset.smul_sum, smul_smul]
  simp only [h]
  exact (PiLp.contDiff_toLp.comp_contMDiff (contMDiff_pi_space.2 fun i =>
    PiLp.contDiff_toLp.comp_contMDiff (contMDiff_pi_space.2 fun j => PropertyP.contMDiff_curvature
      (T.isLocalFrameOn_gaugeFrame k) (fun i => ((QuaternionBundle.isConnection_iff.1 hA k) i).1)
        i j))).contMDiffAt

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

/-- The gradient of the perturbed Chern-Simons function. -/
def gradient (S : SliceTerm F) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
    PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.curvature A (i + 1) (i + 2) x + S.toFun A x i

/-- The connections `A t` run against the gradient of the perturbed Chern-Simons function at the
times in `s`. -/
structure IsFlowLine (S : SliceTerm F) (s : Set ℝ) (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    Prop where
  isConnectionPath : F.IsConnectionPath A
  hasDerivAt : ∀ t ∈ s, ∀ x, HasDerivAt (fun s => A s x) (-S.gradient (A t) x) t

variable (S : SliceTerm F) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [BoundarylessManifold I N] in
theorem gradient_apply (x : N) (i : Fin 3) :
    S.gradient A x i = F.curvature A (i + 1) (i + 2) x + S.toFun A x i := rfl

omit [BoundarylessManifold I N] in
/-- Critical points are the zeros of the gradient. -/
theorem isCritical_iff : S.IsCritical A ↔ F.IsConnection A ∧ ∀ x, S.gradient A x = 0 :=
  and_congr_right fun _ => ⟨fun h x => PiLp.ext fun i => h i x, fun h i x =>
    congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (h x)⟩

/-- The gradient is a form with imaginary values. -/
theorem isConnection_gradient (hA : F.IsConnection A) : F.IsConnection (S.gradient A) := by
  have h := (F.isParallel_curlForm.isSmooth hA.isSmooth_curvature).const_smul (2⁻¹ : ℝ)
  refine ⟨?_, fun x i => ?_⟩
  · convert h.add (S.isConnection hA).1 using 2 with x
    refine PiLp.ext fun i => ?_
    rw [PiLp.add_apply, PiLp.smul_apply, curlForm_apply, gradient_apply]
    congr 1
    show _ = (2⁻¹ : ℝ) • (F.curvature A (i + 1) (i + 2) x - F.curvature A (i + 2) (i + 1) x)
    rw [F.curvature_swap A (i + 2), sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [gradient_apply, Quaternion.re_add, (S.isConnection hA).2, add_zero]
    exact QuaternionBundle.re_curvature hA.2 (hA.1.isDiffAt x) _ _

/-- **The gradient at a gauge transform.** -/
theorem gradient_gaugeTransform [T2Space N] {u : N → ℍ[ℝ]} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (x : N) (i : Fin 3) :
    S.gradient (F.gaugeTransform u A) x i = (u x)⁻¹ * S.gradient A x i * u x := by
  rw [gradient_apply, gradient_apply, S.toFun_gaugeTransform hA hu, mul_add, add_mul,
    QuaternionBundle.curvature_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)]

/-- The norm of the gradient does not change. -/
theorem norm_gradient_gaugeTransform [T2Space N] {u : N → ℍ[ℝ]} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (x : N) : ‖S.gradient (F.gaugeTransform u A) x‖ = ‖S.gradient A x‖ := by
  have hu1 : ‖u x‖ = 1 := hu.2 x
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [S.gradient_gaugeTransform hA hu, norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]

/-- **Solutions on the cylinder** without component in the direction of the time are gradient lines
on the slices. -/
theorem isFlowLine_timeSlice {B : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {s : Set ℝ}
    (hB : F.cylinder.IsConnection B) (h0 : ∀ p, B p 0 = 0) (h : ∀ t ∈ s, ∀ x i,
      F.cylinder.selfDualCurvature B i (t, x) + S.toFun (timeSlice B t) x i = 0) :
    S.IsFlowLine s (timeSlice B) := by
  refine ⟨hB.isConnectionPath_timeSlice, fun t ht x => ?_⟩
  have h1 := MetricBundle.hasDerivAt_cylinder
    (hB.isConnectionPath_timeSlice.isSmooth.isDiffAt (t, x))
  refine h1.congr_deriv (PiLp.ext fun i => ?_)
  have h2 := hB.curvature_cylinder_zero_eq (t, x) i
  have h3 : F.covForm (timeSlice B t) (fun y => B (t, y) 0) x = 0 := by
    rw [show (fun y => B (t, y) 0) = 0 from funext fun y => h0 (t, y)]
    refine PiLp.ext fun i => ?_
    have h4 : F.deriv i 0 x = 0 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
      (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
    simp [QuaternionBundle.covForm_apply, Ring.lie_def, h4]
  rw [h1.deriv, h3, sub_zero] at h2
  have h4 := h t ht x i
  rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h2,
    QuaternionBundle.curvature_cylinder_succ (hB.1.isDiffAt _)] at h4
  rw [PiLp.neg_apply, gradient_apply]
  exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h4)

end SliceTerm

end FurtherProofs.InstantonKnot
