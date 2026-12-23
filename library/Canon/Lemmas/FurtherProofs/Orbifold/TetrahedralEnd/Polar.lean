/-
Polar coordinates of the quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.RoundFrame

/-!
# Polar coordinates of the quaternions

The quaternions of norm less than `r`, without `0`, are one half of a cylinder over the unit
quaternions, on which the time is minus the logarithm of the norm.  In the right-invariant frame the
derivative of the polar coordinates is a dilation after a rotation.

## Main definitions

* `FurtherProofs.Orbifold.TetrahedralEnd.flatFrame`: the flat metric of the quaternions.
* `FurtherProofs.Orbifold.TetrahedralEnd.polar`: polar coordinates.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.exists_derivMatrix_polar`: their derivative.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold
open StatementNotions.Berger

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

section Polar

open Classical in
/-- The direction of a quaternion. -/
private def direction (q : ℍ[ℝ]) : S3 :=
  if h : q = 0 then 1 else ⟨‖q‖⁻¹ • q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

private theorem coe_direction {q : ℍ[ℝ]} (hq : q ≠ 0) : (direction q : ℍ[ℝ]) = ‖q‖⁻¹ • q := by
  rw [direction, dif_neg hq]

private theorem contMDiffAt_direction {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ direction q := by
  let U : TopologicalSpace.Opens ℍ[ℝ] := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 (z : U) : ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : U => (direction z : ℍ[ℝ])) z := by
    have h2 : ContDiffAt ℝ ∞ (fun w : ℍ[ℝ] => (direction w : ℍ[ℝ])) z := by
      refine (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.mpr z.2)).smul
        contDiffAt_id).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds z.2] with w hw using coe_direction hw
    exact contMDiffAt_subtype_iff.mpr h2.contMDiffAt
  have h3 := ContMDiff.codRestrict_sphere (n := 3) (fun z => h1 z) fun z => (direction z).2
  have h4 : ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ (fun z : U => direction z) ⟨q, hq⟩ := h3.contMDiffAt
  exact contMDiffAt_subtype_iff.mp h4

private theorem direction_smul {c : ℝ} (hc : 0 < c) (x : S3) :
    direction (c • (x : ℍ[ℝ])) = x := by
  refine Subtype.ext ?_
  rw [coe_direction (smul_ne_zero hc.ne' (ne_zero_of_mem_unit_sphere x)), norm_smul,
    norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hc.le, inv_smul_smul₀ hc.ne']

private theorem norm_smul_direction (q : ℍ[ℝ]) : ‖q‖ • (direction q : ℍ[ℝ]) = q := by
  by_cases hq : q = 0
  · rw [hq, norm_zero, zero_smul]
  · rw [coe_direction hq, smul_inv_smul₀ (norm_ne_zero_iff.2 hq)]

variable {r : ℝ} (hr : 0 < r)
include hr

private theorem contMDiffAt_polar_symm {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q => (Real.log (r / ‖q‖), direction q)) q := by
  have h1 := norm_ne_zero_iff.2 hq
  exact ContMDiffAt.prodMk ((contDiffAt_const.div (contDiffAt_norm ℝ hq) h1).log
    (div_ne_zero hr.ne' h1)).contMDiffAt (contMDiffAt_direction hq)

theorem norm_smul_coe (t : ℝ) (x : S3) :
    ‖(r * Real.exp (-t)) • (x : ℍ[ℝ])‖ = r * Real.exp (-t) := by
  rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg (by positivity)]

/-- **Polar coordinates** of the quaternions in the ball of radius `r` about `0`. -/
def polar : OpenPartialHomeomorph (ℝ × S3) ℍ[ℝ] where
  toFun p := (r * Real.exp (-p.1)) • (p.2 : ℍ[ℝ])
  invFun q := (Real.log (r / ‖q‖), direction q)
  source := {p | 0 < p.1}
  target := {q | q ≠ 0 ∧ ‖q‖ < r}
  map_source' p hp := by
    refine ⟨norm_ne_zero_iff.1 ?_, ?_⟩ <;> rw [norm_smul_coe hr]
    · positivity
    · exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.2 (neg_neg_of_pos hp))
  map_target' q hq := Real.log_pos ((one_lt_div (norm_pos_iff.2 hq.1)).2 hq.2)
  left_inv' p _ := by
    rw [norm_smul_coe hr, direction_smul (by positivity), ← div_div, div_self hr.ne', one_div,
      Real.log_inv, Real.log_exp, neg_neg]
  right_inv' q hq := by
    rw [Real.exp_neg, Real.exp_log (div_pos hr (norm_pos_iff.2 hq.1)), inv_div,
      mul_div_cancel₀ _ hr.ne', norm_smul_direction]
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun q hq := (contMDiffAt_polar_symm hr hq.1).continuousAt.continuousWithinAt

theorem polar_apply (t : ℝ) (x : S3) :
    polar hr (t, x) = (r * Real.exp (-t)) • (x : ℍ[ℝ]) := rfl

theorem contMDiff_polar : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (polar hr) :=
  ContMDiff.smul (f := fun p : ℝ × S3 => r * Real.exp (-p.1))
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contMDiff.comp contMDiff_fst)
      (contMDiff_coe_sphere.comp contMDiff_snd)

theorem contMDiffOn_polar_symm :
    ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (polar hr).symm (polar hr).target :=
  fun _ hq => (contMDiffAt_polar_symm hr hq.1).contMDiffWithinAt

end Polar

/-- The directions of the coordinates of a quaternion; the first one is turned. -/
def axis : Fin 4 → ℍ[ℝ] := ![-1, imag (EuclideanSpace.single 0 1), imag (EuclideanSpace.single 1 1),
  imag (EuclideanSpace.single 2 1)]

theorem axis_succ (i : Fin 3) : axis i.succ = imag (EuclideanSpace.single i 1) := by
  fin_cases i <;> rfl

theorem sum_smul_axis (c : Fin 4 → ℝ) : ∑ i, c i • axis i = ⟨-c 0, c 1, c 2, c 3⟩ := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [axis, Fin.sum_univ_succ]

private theorem linearIndependent_axis : LinearIndependent ℝ axis :=
  Fintype.linearIndependent_iff.2 fun c hc i => by
    have h := (sum_smul_axis c).symm.trans hc
    have h0 := congrArg QuaternionAlgebra.re h
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    fin_cases i
    exacts [neg_eq_zero.1 h0, h1, h2, h3]

/-- **The flat metric** of the quaternions. -/
def flatFrame : InstantonKnot.MetricFrame 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ] 4 :=
  .ofFrame (e := fun i _ => axis i) ⟨fun _ => linearIndependent_axis, fun _ q _ =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![-q.re, q.imI, q.imJ, q.imK],
      (sum_smul_axis _).trans (Quaternion.ext _ _ (neg_neg _) rfl rfl rfl)⟩,
    fun _ => contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩

/-- Right multiplication with a quaternion in the directions of the coordinates. -/
private def axisMatrix (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
    q.imI, q.re, -q.imK, q.imJ;
    q.imJ, q.imK, q.re, -q.imI;
    q.imK, -q.imJ, q.imI, q.re]

private theorem axis_mul (q : ℍ[ℝ]) (i : Fin 4) :
    axis i * q = ∑ l, axisMatrix q i l • axis l := by
  rw [sum_smul_axis]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp [axis, axisMatrix]

private theorem axisMatrix_mem {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    axisMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · ext i l
    fin_cases i <;> fin_cases l <;>
      simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith
  · have h2 : (axisMatrix q).det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 := by
      simp [axisMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [h2, h1, one_pow]

/-- **The derivative of the polar coordinates** is a dilation after a rotation. -/
theorem exists_derivMatrix_polar {r : ℝ} (hr : 0 < r) (p : ℝ × S3) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      roundFrame.cylinder.derivMatrix flatFrame (polar hr) p = (r * Real.exp (-p.1)) • R := by
  refine ⟨_, axisMatrix_mem (norm_eq_of_mem_sphere p.2), ?_⟩
  refine flatFrame.eq_of_sum_smul_frame_eq (x := polar hr p) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ p i).symm.trans ?_
  have hp : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (polar hr) p :=
    (contMDiff_polar hr).mdifferentiableAt (by simp)
  have h1 : ∑ l, ((r * Real.exp (-p.1)) • axisMatrix p.2) i l • axis l =
      (r * Real.exp (-p.1)) • (axis i * (p.2 : ℍ[ℝ])) := by
    rw [axis_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
  refine Eq.trans ?_ h1.symm
  refine Fin.cases ?_ (fun i => ?_) i
  · refine (InstantonKnot.frameDeriv_cylinderFrame_zero (e := roundFrame.frame) hp).trans ?_
    refine (((hasDerivAt_neg p.1).exp.const_mul r).smul_const (p.2 : ℍ[ℝ])).deriv.trans ?_
    rw [show axis 0 = -1 from rfl, mul_neg_one, mul_neg, neg_smul, neg_one_mul, smul_neg]
  · refine (InstantonKnot.frameDeriv_cylinderFrame_succ (e := roundFrame.frame) hp i).trans ?_
    refine (congrArg (fun L : TangentSpace (𝓡 3) p.2 →L[ℝ] ℍ[ℝ] => L (roundFrame.frame i p.2))
      (mvfderiv_clm_comp ((r * Real.exp (-p.1)) • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (mdifferentiableAt_coe p.2))).trans ?_
    exact congrArg ((r * Real.exp (-p.1)) • ·) ((deriv_rightFrame p.2
      (EuclideanSpace.single i 1)).trans (by rw [axis_succ]))

end FurtherProofs.Orbifold.TetrahedralEnd
