/-
The closed disc as a surface with boundary.
-/
import Canon.Lemmas.FurtherNotions.BorderedSurface.Equivalence

/-!
# The closed disc

Every point of the circle is the edge point of a half-plane of the closed unit disc, in polar
coordinates. So the closed disc has the category of ribbon diagrams of the open disc.

## Main definitions

* `FurtherNotions.BorderedSurface.closedDisc`: the closed unit disc of the plane.

## Main statements

* `FurtherNotions.BorderedSurface.isCompact_boundary_closedDisc`,
  `FurtherNotions.BorderedSurface.exists_isHalfPlane_closedDisc`: it is a surface with compact boundary.
-/

open Set Function TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherNotions.BorderedSurface

/-- The closed unit disc of the plane. -/
def closedDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The closed disc is compact. -/
theorem isCompact_closedDisc : IsCompact closedDisc := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  exact max_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2]))
    (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1]))

/-- The boundary of the disc is compact. -/
theorem isCompact_boundary_closedDisc : IsCompact (closedDisc \ interior closedDisc) :=
  isCompact_closedDisc.inter_right isOpen_interior.isClosed_compl

/-- The points of the boundary lie on the circle. -/
theorem eq_one_of_mem_boundary {p : ℝ × ℝ} (hp : p ∈ closedDisc \ interior closedDisc) :
    p.1 ^ 2 + p.2 ^ 2 = 1 := by
  refine le_antisymm hp.1 (not_lt.1 fun h => hp.2 ?_)
  have hs : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} ⊆ closedDisc :=
    ofPred_subset_ofPred.2 fun _ => le_of_lt
  exact interior_maximal hs (isOpen_lt (by fun_prop) continuous_const) h

/-- Polar coordinates near the point at the angle `θ` of the circle, with the radius falling from
`3 / 2` to `1 / 2`. -/
def polar (θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - Real.arctan q.1 / π) * Real.cos (θ - Real.arctan q.2),
    (1 - Real.arctan q.1 / π) * Real.sin (θ - Real.arctan q.2))

/-- The radius in the polar coordinates is positive. -/
theorem radius_pos (x : ℝ) : 0 < 1 - Real.arctan x / π := by
  have h : Real.arctan x / π < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]
  linarith

/-- The sum of the squares of the two coordinates is the square of the radius. -/
theorem polar_sq (θ : ℝ) (q : ℝ × ℝ) :
    (polar θ q).1 ^ 2 + (polar θ q).2 ^ 2 = (1 - Real.arctan q.1 / π) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (θ - Real.arctan q.2)
  simp only [polar, mul_pow, ← mul_add, h, mul_one]

/-- Different polar coordinates give different points. -/
theorem polar_injective (θ : ℝ) : Injective (polar θ) := by
  intro q q' h
  have hr : 1 - Real.arctan q.1 / π = 1 - Real.arctan q'.1 / π := by
    rw [← sq_eq_sq₀ (radius_pos _).le (radius_pos _).le, ← polar_sq θ, h, polar_sq θ]
  have h1 : Real.arctan q.1 = Real.arctan q'.1 := by
    have := Real.pi_pos.ne'
    field_simp at hr
    linarith
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [polar, hr] at hc hs
  have hc' := mul_left_cancel₀ (radius_pos _).ne' hc
  have hs' := mul_left_cancel₀ (radius_pos _).ne' hs
  have h0 : Real.sin (Real.arctan q'.2 - Real.arctan q.2) = 0 := by
    rw [show Real.arctan q'.2 - Real.arctan q.2 =
      (θ - Real.arctan q.2) - (θ - Real.arctan q'.2) by ring, Real.sin_sub, hc', hs']
    ring
  have h2 : Real.arctan q'.2 - Real.arctan q.2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [Real.arctan_lt_pi_div_two q.2, Real.neg_pi_div_two_lt_arctan q'.2])
      (by linarith [Real.arctan_lt_pi_div_two q'.2, Real.neg_pi_div_two_lt_arctan q.2])).1 h0
  exact Prod.ext (Real.arctan_injective h1) (Real.arctan_injective (by linarith))

/-- The polar coordinates are smooth. -/
theorem contDiff_polar (θ : ℝ) : ContDiff ℝ ∞ (polar θ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - Real.arctan q.1 / π :=
    contDiff_const.sub ((Real.contDiff_arctan.comp contDiff_fst).div_const _)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ - Real.arctan q.2 :=
    contDiff_const.sub (Real.contDiff_arctan.comp contDiff_snd)
  exact (h1.mul (Real.contDiff_cos.comp h2)).prodMk (h1.mul (Real.contDiff_sin.comp h2))

/-- The derivative of the polar coordinates has positive determinant. -/
theorem det_polar_pos (θ : ℝ) (q : ℝ × ℝ) : 0 < (fderiv ℝ (polar θ) q).det := by
  have hr := (((Real.hasDerivAt_arctan q.1).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ))).mul_const π⁻¹).const_sub 1
  have hφ := ((Real.hasDerivAt_arctan q.2).comp_hasFDerivAt q
    (hasFDerivAt_snd (𝕜 := ℝ))).const_sub θ
  have e : fderiv ℝ (polar θ) q = _ := ((hr.mul hφ.cos).prodMk (hr.mul hφ.sin)).fderiv
  have hpos : 0 < π⁻¹ * (1 / (1 + q.1 ^ 2)) * (1 / (1 + q.2 ^ 2)) * (1 - Real.arctan q.1 * π⁻¹) :=
    mul_pos (by positivity) (radius_pos q.1)
  rw [e, det_plane]
  refine hpos.trans_eq ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, comp_apply]
  linear_combination (-(π⁻¹ * (1 / (1 + q.1 ^ 2)) * (1 / (1 + q.2 ^ 2)) *
    (1 - Real.arctan q.1 * π⁻¹))) * Real.cos_sq_add_sin_sq (θ - Real.arctan q.2)

/-- **The boundary points of the disc are edge points of half-planes.** -/
theorem exists_isHalfPlane_closedDisc {p : ℝ × ℝ} (hp : p ∈ closedDisc \ interior closedDisc) :
    ∃ χ : PlaneEmbedding (ℝ × ℝ), IsHalfPlane closedDisc χ ∧ χ.toFun 0 = p := by
  have h1 := eq_one_of_mem_boundary hp
  set z : ℂ := ⟨p.1, p.2⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
  refine ⟨⟨polar z.arg, (contDiff_polar _).contMDiff, polar_injective _, fun q => ?_⟩,
    fun q => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact det_polar_pos _ q
  · show (polar z.arg q).1 ^ 2 + (polar z.arg q).2 ^ 2 ≤ 1 ↔ 0 ≤ q.1
    rw [polar_sq, sq_le_one_iff₀ (radius_pos _).le, sub_le_self_iff,
      le_div_iff₀ Real.pi_pos, zero_mul, Real.arctan_nonneg]
  · show polar z.arg 0 = p
    simp only [polar, Prod.fst_zero, Prod.snd_zero, Real.arctan_zero, zero_div, sub_zero, one_mul,
      Complex.cos_arg hz0, Complex.sin_arg, hn, div_one]
    rfl

end FurtherNotions.BorderedSurface

end
