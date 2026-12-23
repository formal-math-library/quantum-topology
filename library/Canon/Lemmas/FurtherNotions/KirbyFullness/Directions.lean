/-
Charts of directions in space: the central and the stereographic projection.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Tube
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Charts of directions in space

The directions in the upper half-space are parametrised by the plane by the central projection, and
the directions different from a given one by the stereographic projection.

## Main results

* `FurtherNotions.KirbyFullness.isDirections_central`: the central projection, of the upper half-space
  or of the lower one.
* `FurtherNotions.KirbyFullness.exists_isDirections_ne`: the stereographic projection.
-/

open Set Function Filter Topology FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherNotions.KirbyFullness

/-- The direction in the half-space `0 < ε z` with the slopes `x`. -/
def centralDirection (ε : ℝ) (x : E2) : Space :=
  (√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ • !₂[x 0, x 1, ε]

/-- The slopes of a vector in the half-space `0 < ε z`. -/
def slopes (ε : ℝ) (v : Space) : E2 :=
  !₂[v 0 / (ε * v 2), v 1 / (ε * v 2)]

/-- The central projection is a chart of the directions in the upper half-space for `ε = 1`, and of
those in the lower one for `ε = -1`. -/
theorem isDirections_central {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsDirections (centralDirection ε) (slopes ε) {v | 0 < ε * v 2} := by
  have hpos : ∀ x : E2, 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := fun x => by positivity
  have hs : ∀ x : E2, 0 < (√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (hpos x))
  have hnorm : ∀ x : E2, ‖(!₂[x 0, x 1, ε] : Space)‖ = √(1 + x 0 ^ 2 + x 1 ^ 2) := fun x => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    show x 0 ^ 2 + x 1 ^ 2 + ε ^ 2 = _
    rw [hε]
    ring
  refine ⟨?_, fun x => ?_, fun x r hr => ?_, fun x r hr => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine ContDiff.smul (ContDiff.inv (ContDiff.sqrt (by fun_prop) fun x => (hpos x).ne')
      fun x => (Real.sqrt_pos.2 (hpos x)).ne') ?_
    exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  · rw [centralDirection, norm_smul, hnorm, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos x)).ne'
  · show 0 < ε * (r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * ε))
    have h1 := mul_pos hr (hs x)
    calc (0 : ℝ) < r * (√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * ε ^ 2 := by rwa [hε, mul_one]
      _ = _ := by ring
  · have h1 := mul_pos hr (hs x)
    have h2 : ε * (r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * ε)) = r * (√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ := by
      linear_combination r * (√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * hε
    ext i
    fin_cases i
    · show r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * x 0) /
        (ε * (r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * ε))) = x 0
      rw [h2, ← mul_assoc, mul_div_cancel_left₀ _ h1.ne']
    · show r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * x 1) /
        (ε * (r * ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * ε))) = x 1
      rw [h2, ← mul_assoc, mul_div_cancel_left₀ _ h1.ne']
  · have h0 : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : Space => v i) v := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun v : Space => ε * v 2) v := contDiffAt_const.mul (h0 2)
    exact contDiffAt_euclidean.2 fun i => by
      fin_cases i
      · exact (h0 0).div h1 (ne_of_gt hv)
      · exact (h0 1).div h1 (ne_of_gt hv)
  · have hv : 0 < ε * v 2 := hv
    have h1 : (ε * v 2) • (!₂[slopes ε v 0, slopes ε v 1, ε] : Space) = v := by
      ext i
      fin_cases i
      · exact mul_div_cancel₀ _ hv.ne'
      · exact mul_div_cancel₀ _ hv.ne'
      · show ε * v 2 * ε = v 2
        linear_combination v 2 * hε
    have h2 : ‖v‖ = ε * v 2 * √(1 + slopes ε v 0 ^ 2 + slopes ε v 1 ^ 2) := by
      conv_lhs => rw [← h1, norm_smul, hnorm, Real.norm_of_nonneg hv.le]
    rw [centralDirection, smul_smul, h2, mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos _)).ne', mul_one, h1]

/-- **Stereographic projection.**  The directions different from the direction of the unit vector
`q` are parametrised by the plane, and those far from `q` by a disc round `0`. -/
theorem exists_isDirections_ne {q : Space} (hq : ‖q‖ = 1) :
    ∃ N P, IsDirections N P {v | ⟪q, v⟫ < ‖v‖} ∧
      ∀ x, ⟪q, N x⟫ * (‖x‖ ^ 2 + 4) = ‖x‖ ^ 2 - 4 := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  let e : (ℝ ∙ q)ᗮ ≃ₗᵢ[ℝ] E2 := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hq0).repr
  have hne : ∀ w, (stereoInvFun hq w : Space) ≠ q := fun w h =>
    stereoInvFun_ne_north_pole hq w (Subtype.ext h)
  have hnorm : ∀ w, ‖(stereoInvFun hq w : Space)‖ = 1 := fun w =>
    mem_sphere_zero_iff_norm.1 (stereoInvFun hq w).2
  refine ⟨fun x => stereoInvFun hq (e.symm x), fun v => e (stereoToFun q (‖v‖⁻¹ • v)),
    ⟨?_, fun x => hnorm _, fun x r hr => ?_, fun x r hr => ?_, fun v hv => ?_, fun v hv => ?_⟩,
    fun x => ?_⟩
  · exact contDiff_stereoInvFunAux.comp
      ((ℝ ∙ q)ᗮ.subtypeL.contDiff.comp e.symm.toContinuousLinearEquiv.contDiff)
  · show ⟪q, r • (stereoInvFun hq (e.symm x) : Space)⟫ < ‖r • (stereoInvFun hq (e.symm x) : Space)‖
    rw [inner_smul_right, norm_smul, hnorm, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left
      ((inner_lt_one_iff_real_of_norm_eq_one hq (hnorm _)).2 (hne _).symm) hr
  · show e (stereoToFun q (‖r • (stereoInvFun hq (e.symm x) : Space)‖⁻¹ • r •
      (stereoInvFun hq (e.symm x) : Space))) = x
    rw [norm_smul, hnorm, Real.norm_of_nonneg hr.le, mul_one, inv_smul_smul₀ hr.ne',
      stereo_right_inv, e.apply_symm_apply]
  · have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h1 : ‖v‖⁻¹ • v ∈ {x : Space | innerSL ℝ q x ≠ (1 : ℝ)} := by
      show ⟪q, ‖v‖⁻¹ • v⟫ ≠ 1
      rw [inner_smul_right, ← div_eq_inv_mul]
      exact ((div_lt_one (norm_pos_iff.2 hv0)).2 hv).ne
    have h2 : ContDiffAt ℝ ∞ (stereoToFun q) (‖v‖⁻¹ • v) :=
      contDiffOn_stereoToFun.contDiffAt ((isOpen_ne_fun (innerSL ℝ q).continuous
        continuous_const).mem_nhds h1)
    have h3 : ContDiffAt ℝ ∞ (fun v : Space => ‖v‖⁻¹ • v) v :=
      ((contDiffAt_norm ℝ hv0).inv (norm_ne_zero_iff.2 hv0)).smul contDiffAt_id
    exact e.toContinuousLinearEquiv.contDiff.contDiffAt.comp v
      (ContDiffAt.comp (g := stereoToFun q) v h2 h3)
  · have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Space) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    have h2 : ‖v‖⁻¹ • v ≠ q := fun h => by
      have hv' : ⟪q, v⟫ < ‖v‖ := hv
      rw [← h, inner_smul_left, real_inner_self_eq_norm_sq] at hv'
      refine hv'.ne ?_
      show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖
      field_simp
    show ‖v‖ • (stereoInvFun hq (e.symm (e (stereoToFun q (‖v‖⁻¹ • v)))) : Space) = v
    rw [e.symm_apply_apply, stereo_left_inv hq (x := ⟨_, h1⟩) h2,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
  · have h1 : ⟪q, ((e.symm x : (ℝ ∙ q)ᗮ) : Space)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e.symm x).2
    show ⟪q, (stereoInvFun hq (e.symm x) : Space)⟫ * _ = _
    rw [stereoInvFun_apply, e.symm.norm_map, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, h1, real_inner_self_eq_norm_sq, hq]
    field_simp
    ring

end FurtherNotions.KirbyFullness

end
