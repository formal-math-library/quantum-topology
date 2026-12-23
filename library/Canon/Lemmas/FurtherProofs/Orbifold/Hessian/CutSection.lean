/-
Smooth sections over one closed orbifold cut off and carried to another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutJets

/-!
# Cutting off smooth sections

Open sets of two closed orbifolds with bundles are identified, and a cut-off lives on both.  The
product with the cut-off carries smooth sections from one orbifold to the other one.  It commutes
with operators of first order up to a bounded term.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.cutSection`: the map.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.inner_cutSection`: its adjoint.
* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.exists_norm_operator_cutSection_sub_le`: it
  almost commutes with operators of first order.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [CompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {δ : ℝ} {χ : N → ℝ}
  {χ' : M → ℝ}

/-- Sections which are bounded by sections over another orbifold. -/
private theorem norm_le_of_forall_norm_le [T2Space M] [T2Space N] (h : T'.IsIdentification T j)
    {v : SmoothSection F'} {w : SmoothSection F} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x ∈ j.source, ‖v x‖ ≤ C * ‖w (j x)‖) (hv' : ∀ x ∉ j.source, v x = 0) :
    ‖v‖ ≤ C * ‖w‖ := by
  borelize M N
  rw [← LinearIsometry.norm_map (SmoothSection.toLp F') v,
    ← LinearIsometry.norm_map (SmoothSection.toLp F) w]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := C)
    (g := h.carryLp V (SmoothSection.toLp F w)) ?_).trans
      (mul_le_mul_of_nonneg_left (h.norm_carryLp_le _) hC)
  filter_upwards [v.coeFn_toLp, h.coeFn_carryLp (SmoothSection.toLp F w),
    h.ae_comp w.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ j.source
  · rw [indicator_of_mem hx, Function.comp_apply, h3 hx]
    exact hv x hx
  · rw [hv' x hx, norm_zero]
    positivity

namespace MetricFrame.IsSharedCutoff

variable (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)

/-- **Cutting off smooth sections.** -/
def cutSection : SmoothSection F →ₗ[ℝ] SmoothSection F' where
  toFun w := .mk F' (fun x => χ x • w (j x)) (h.isSmooth_smul_comp hF w.isSmooth)
  map_add' v w := DFunLike.ext _ _ fun x => smul_add (χ x) (v (j x)) (w (j x))
  map_smul' c w := DFunLike.ext _ _ fun x => smul_comm (χ x) c (w (j x))

theorem cutSection_apply (w : SmoothSection F) (x : N) :
    h.cutSection hF w x = χ x • w (j x) := rfl

/-- To cut off and to go back is to multiply with the square of the cut-off. -/
theorem cutSection_symm_cutSection_apply (w : SmoothSection F) (y : M) :
    h.symm.cutSection hF.symm (h.cutSection hF w) y = χ' y ^ 2 • w y := by
  rw [cutSection_apply, cutSection_apply]
  by_cases hy : y ∈ j.target
  · rw [← h.apply_eq _ (j.map_target hy), j.right_inv hy, smul_smul, sq]
  · rw [h.symm.eq_zero hy, zero_smul, sq, zero_mul, zero_smul]

/-- **The adjoint** is the map in the other direction. -/
theorem inner_cutSection (w : SmoothSection F) (v : SmoothSection F') :
    ⟪h.cutSection hF w, v⟫ = ⟪w, h.symm.cutSection hF.symm v⟫ := by
  borelize M N
  rw [SmoothSection.inner_def, SmoothSection.inner_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.source) fun x hx => by
      rw [cutSection_apply, h.eq_zero hx, zero_smul, inner_zero_left],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.target) fun y hy => by
      rw [cutSection_apply, h.symm.eq_zero hy, zero_smul, inner_zero_right],
    ← h.toIsIdentification.integral_comp (w.isSmooth.contMDiff_inner
      (h.symm.cutSection hF.symm v).isSmooth).continuous.aestronglyMeasurable]
  refine setIntegral_congr_fun j.open_source.measurableSet fun x hx => ?_
  simp only [cutSection_apply]
  rw [h.apply_eq x hx, j.left_inv hx, real_inner_smul_left, real_inner_smul_right]

/-- **Operators of first order** commute with cutting off up to a bounded term. -/
theorem exists_norm_operator_cutSection_sub_le [T2Space M] [T2Space N] {β : Fin n → V →L[ℝ] V}
    (hβ : IsParallelSymbol F F β) (hβ' : IsParallelSymbol F' F' β) : ∃ C : ℝ, ∀ w,
      ‖hβ'.operator (h.cutSection hF w) - h.cutSection hF (hβ.operator w)‖ ≤ C * ‖w‖ := by
  have h1 (w : SmoothSection F) (x : N) : (hβ'.operator (h.cutSection hF w) -
      h.cutSection hF (hβ.operator w)) x =
        InstantonKnot.symbolMap β (T'.tensorDeriv V χ x (w (j x))) := by
    have h2 := congrArg (InstantonKnot.symbolMap β) (h.gradient_smul_comp hF w.isSmooth x)
    rw [map_add, map_smul] at h2
    exact sub_eq_of_eq_add' h2
  refine ⟨‖InstantonKnot.symbolMap β‖ * δ, fun w => norm_le_of_forall_norm_le h.toIsIdentification
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) h.nonneg) (fun x _ => ?_) fun x hx => ?_⟩
  · rw [h1, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (h.norm_tensorDeriv_le x _) (ContinuousLinearMap.opNorm_nonneg _))
  · rw [h1, h.tensorDeriv_eq_zero hx, zero_apply, map_zero]

end MetricFrame.IsSharedCutoff

end FurtherProofs.Orbifold
