/-
The group `SL(2, ℂ)` as a Lie group.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The special linear group as a Lie group

The group `SL(2, ℂ)` is a submanifold of the space of complex matrices.  Near the unit a matrix is
determined by three of its entries, and this gives coordinates in the matrices of trace zero.  So it
is a real Lie group modelled on these matrices, and the differential of the inclusion at the unit is
the inclusion of the Lie algebra.

## Main definitions

* `Published3.SpecialLinear.chartedSpace`: the charts.

## Main results

* `Published3.SpecialLinear.lieGroup`: the structure of a Lie group.
* `Published3.SpecialLinear.hasMFDerivAt_coe_one`: the differential of the inclusion at the unit.
* `Published3.SpecialLinear.adRepresentation_apply`: the adjoint representation.
-/

open Filter Topology Matrix Set
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace Published3.SpecialLinear

/-- The complex matrices with two rows and two columns. -/
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrices of trace zero. -/
abbrev Traceless : Submodule ℝ M₂ := LinearMap.ker (traceLinearMap (Fin 2) ℝ ℂ)

/-- The matrix of trace zero with three of the entries of a matrix. -/
def toTraceless : M₂ →ₗ[ℝ] Traceless :=
  LinearMap.codRestrict Traceless
    { toFun A := !![A 0 0, A 0 1; A 1 0, -A 0 0]
      map_add' A B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' r A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
    fun A => by simp [trace_fin_two]

/-- The matrix of determinant one that differs from `1 + X` in the last entry only. -/
def param (X : Traceless) : M₂ :=
  1 + X.1 + ((X.1 0 0 ^ 2 + X.1 0 1 * X.1 1 0) * (1 + X.1 0 0)⁻¹) • single 1 1 1

/-- The entries are smooth functions. -/
theorem contDiff_entry (i j : Fin 2) : ContDiff ℝ ∞ fun X : Traceless => X.1 i j :=
  (LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℝ ℂ i j).comp Traceless.subtype)).contDiff

/-- The parametrisation is smooth where the first entry is not zero. -/
theorem contDiffOn_param : ContDiffOn ℝ ∞ param {X : Traceless | 1 + X.1 0 0 ≠ 0} :=
  (contDiff_const.add Traceless.subtypeL.contDiff).contDiffOn.add
    (((((contDiff_entry 0 0).pow 2).add ((contDiff_entry 0 1).mul
      (contDiff_entry 1 0))).contDiffOn.mul
        ((contDiff_const.add (contDiff_entry 0 0)).contDiffOn.inv fun _ hX => hX)).smul
          contDiffOn_const)

/-- Slice data of `SL(2, ℂ)` at the unit. -/
def sliceOne : Manifold.SliceAt 𝓘(ℝ, M₂) Traceless {A : M₂ | A.det = 1} 1 where
  U := {A | A 0 0 ≠ 0}
  V := {X | 1 + X.1 0 0 ≠ 0}
  proj A := toTraceless (A - 1)
  param := param
  isOpen_U := isOpen_ne.preimage (continuous_apply_apply 0 0)
  isOpen_V := isOpen_ne.preimage (continuous_const.add (contDiff_entry 0 0).continuous)
  mem_U := by simp
  contMDiffOn_proj := ((LinearMap.toContinuousLinearMap toTraceless).contDiff.comp
    (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn
  contMDiffOn_param := contDiffOn_param.contMDiffOn
  proj_param X hX := by
    have hX' : 1 + X.1 0 0 ≠ 0 := hX
    have h : X.1 1 1 = -X.1 0 0 := by
      have := X.2
      rw [LinearMap.mem_ker, traceLinearMap_apply, trace_fin_two] at this
      linear_combination this
    refine ⟨⟨?_, by simpa [param] using hX'⟩, ?_⟩
    · rw [mem_ofPred_eq, det_fin_two]
      simp only [param, Matrix.add_apply, Matrix.smul_apply, h]
      simp
      field_simp
      ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [toTraceless, param, h]
  param_proj A hA := by
    obtain ⟨h1, h2⟩ := hA
    rw [mem_ofPred_eq, det_fin_two] at h1
    have h2' : A 0 0 ≠ 0 := h2
    refine ⟨by simpa [toTraceless] using h2', ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toTraceless, param]
    field_simp
    linear_combination -h1

/-- A translate of the slice data at the unit is slice data at another element of the group. -/
def slice (p : SL(2, ℂ)) : Manifold.SliceAt 𝓘(ℝ, M₂) Traceless
    {A : M₂ | A.det = 1} p.1 where
  U := (fun A => (p⁻¹).1 * A) ⁻¹' sliceOne.U
  V := sliceOne.V
  proj A := sliceOne.proj ((p⁻¹).1 * A)
  param v := p.1 * sliceOne.param v
  isOpen_U := sliceOne.isOpen_U.preimage (continuous_const_mul _)
  isOpen_V := sliceOne.isOpen_V
  mem_U := by
    have h : (p⁻¹).1 * p.1 = 1 := congrArg Subtype.val (inv_mul_cancel p)
    rw [mem_preimage, h]
    exact sliceOne.mem_U
  contMDiffOn_proj := sliceOne.contMDiffOn_proj.comp
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ hA => hA
  contMDiffOn_param := (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
    sliceOne.contMDiffOn_param
  proj_param v hv := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := sliceOne.proj_param v hv
    have h : (p⁻¹).1 * (p.1 * sliceOne.param v) = sliceOne.param v := by
      rw [← mul_assoc, show (p⁻¹).1 * p.1 = 1 from congrArg Subtype.val (inv_mul_cancel p), one_mul]
    refine ⟨⟨?_, by rw [mem_preimage, h]; exact h2⟩, by rw [h]; exact h3⟩
    rw [mem_ofPred_eq, det_mul, p.2, one_mul]
    exact h1
  param_proj A hA := by
    obtain ⟨h1, h2⟩ := sliceOne.param_proj ((p⁻¹).1 * A)
      ⟨by rw [mem_ofPred_eq, det_mul, (p⁻¹).2, one_mul]; exact hA.1, hA.2⟩
    refine ⟨h1, ?_⟩
    rw [h2, ← mul_assoc, show p.1 * (p⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel p),
      one_mul]

/-- The charts of `SL(2, ℂ)`, with values in the matrices of trace zero. -/
@[instance_reducible]
def chartedSpace : ChartedSpace Traceless SL(2, ℂ) :=
  Manifold.sliceChartedSpace slice

attribute [local instance] chartedSpace

/-- The inclusion of `SL(2, ℂ)` in the matrices is smooth. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, Traceless) 𝓘(ℝ, M₂) ∞
    (fun A : SL(2, ℂ) => A.1) :=
  Manifold.contMDiff_slice_val slice

/-- A map into `SL(2, ℂ)` is smooth exactly when it is smooth as a map into the matrices. -/
theorem contMDiff_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → SL(2, ℂ)} :
    ContMDiff J 𝓘(ℝ, Traceless) ∞ f ↔
      ContMDiff J 𝓘(ℝ, M₂) ∞ fun x => (f x).1 :=
  ⟨fun h => contMDiff_coe.comp h, fun h => Manifold.contMDiff_slice_of_comp_val slice h⟩

/-- **The group `SL(2, ℂ)` is a Lie group**, modelled on the matrices of trace zero. -/
theorem lieGroup : LieGroup 𝓘(ℝ, Traceless) ∞ SL(2, ℂ) where
  toIsManifold := Manifold.isManifold_slice slice
  contMDiff_mul := contMDiff_iff.2 (by
    have h : ContDiff ℝ ∞ fun p : M₂ × M₂ => p.1 * p.2 := contDiff_fst.mul contDiff_snd
    exact h.contMDiff.comp ((contMDiff_coe.comp contMDiff_fst).prodMk_space
      (contMDiff_coe.comp contMDiff_snd)))
  contMDiff_inv := contMDiff_iff.2 (by
    have h : ContDiff ℝ ∞ fun A : M₂ => A.trace • (1 : M₂) - A :=
      ((traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.smul contDiff_const).sub
        contDiff_id
    refine (h.contMDiff.comp contMDiff_coe).congr fun A => ?_
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two])

/-- The differential of the parametrisation at zero is the inclusion. -/
theorem hasFDerivAt_param : HasFDerivAt param Traceless.subtypeL 0 := by
  have h (i j : Fin 2) := ((contDiff_entry i j).differentiable (by simp) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun X : Traceless => X.1 0 0 ^ 2 + X.1 0 1 * X.1 1 0)
      (0 : Traceless →L[ℝ] ℂ) 0 :=
    (((h 0 0).pow 2).add ((h 0 1).mul (h 1 0))).congr_fderiv (by ext; simp)
  have h2 : DifferentiableAt ℝ (fun X : Traceless => (1 + X.1 0 0)⁻¹) 0 :=
    ((h 0 0).differentiableAt.const_add 1).inv (by simp)
  have h3 := (h1.mul h2.hasFDerivAt).smul_const (single 1 1 1 : M₂)
  have h4 := (Traceless.subtypeL.hasFDerivAt (x := 0)).const_add (1 : M₂)
  exact (h4.add h3).congr_fderiv (by ext; simp)

/-- **The Lie algebra of `SL(2, ℂ)`**: the differential of the inclusion in the matrices at the unit
is the inclusion of the matrices of trace zero. -/
theorem hasMFDerivAt_coe_one : HasMFDerivAt 𝓘(ℝ, Traceless) 𝓘(ℝ, M₂) (fun A : SL(2, ℂ) => A.1) 1
    Traceless.subtypeL := by
  have h1 : extChartAt 𝓘(ℝ, Traceless) (1 : SL(2, ℂ)) 1 = 0 := by
    show toTraceless ((1⁻¹ : SL(2, ℂ)).1 * 1 - 1) = 0
    rw [inv_one, SpecialLinearGroup.coe_one, mul_one, sub_self, map_zero]
  have hw : (fun v => (((slice 1).chart.symm v : SL(2, ℂ)) : M₂)) =ᶠ[𝓝 0] param := by
    filter_upwards [sliceOne.isOpen_V.mem_nhds (show (0 : Traceless) ∈ sliceOne.V by
      simp [sliceOne])] with v hv
    rw [(slice 1).val_chart_symm hv]
    exact one_mul _
  refine ⟨(contMDiff_coe 1).continuousAt, ?_⟩
  rw [h1]
  exact (hasFDerivAt_param.congr_of_eventuallyEq hw).hasFDerivWithinAt

attribute [local instance] lieGroup

/-- The conjugation with a matrix of determinant one. -/
def conjL (A : SL(2, ℂ)) : M₂ →L[ℝ] M₂ :=
  ((ContinuousLinearMap.mul ℝ M₂).flip A⁻¹.1).comp (ContinuousLinearMap.mul ℝ M₂ A.1)

/-- The differential at the unit of the conjugation with a matrix, as a map into the matrices. -/
theorem hasMFDerivAt_conj (A : SL(2, ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Traceless) 𝓘(ℝ, M₂) (fun B : SL(2, ℂ) => (A * B * A⁻¹).1) 1
      ((conjL A).comp Traceless.subtypeL) := by
  have h : HasMFDerivAt 𝓘(ℝ, M₂) 𝓘(ℝ, M₂) (conjL A) (1 : SL(2, ℂ)).1 (conjL A) :=
    (conjL A).hasFDerivAt.hasMFDerivAt
  exact h.comp (1 : SL(2, ℂ)) hasMFDerivAt_coe_one

/-- **The adjoint representation** of `SL(2, ℂ)` is the conjugation of matrices of trace zero. -/
theorem adRepresentation_apply (A : SL(2, ℂ)) (X : Traceless) :
    (@id Traceless (LieGroup.adRepresentation 𝓘(ℝ, Traceless) SL(2, ℂ) A X)).1 =
      A.1 * X.1 * A⁻¹.1 := by
  have hc : MDifferentiableAt 𝓘(ℝ, Traceless) 𝓘(ℝ, Traceless) (fun B : SL(2, ℂ) => A * B * A⁻¹) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, Traceless)) (n := ∞) (a := A⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, Traceless)) (n := ∞) (a := A))).contMDiffAt.mdifferentiableAt
        (by simp)
  have h : HasMFDerivAt 𝓘(ℝ, Traceless) 𝓘(ℝ, M₂) (fun A : SL(2, ℂ) => A.1) (A * 1 * A⁻¹)
      Traceless.subtypeL := by
    rw [mul_one, mul_inv_cancel]
    exact hasMFDerivAt_coe_one
  exact DFunLike.congr_fun
    (hasMFDerivAt_unique (h.comp 1 hc.hasMFDerivAt) (hasMFDerivAt_conj A)) X

end Published3.SpecialLinear
