/-
The coordinates of the handle are onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Slide
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The coordinates of the handle are onto

The coordinates of the handle are all points of the three-space but the origin, and the points of
the handle depend smoothly on them.  The reflection which exchanges the two ends of the handle is
the inversion in these coordinates.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.ofOffset`: the point with a given position relative to the
  ellipse.
* `FurtherProofs.InstantonKnot.Handle.reflect`: the reflection.

## Main results

* `FurtherProofs.InstantonKnot.Handle.slide_reflect`: the reflection in the coordinates.
* `FurtherProofs.InstantonKnot.Handle.image_slide`,
  `FurtherProofs.InstantonKnot.Handle.contDiffOn_invFunOn_slide`: the inverse of the coordinates.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)} {t : ℝ} {y z : EuclideanSpace ℝ (Fin 3)}

/-- The point at the height `t` with the given position relative to the ellipse. -/
def ofOffset (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (t, !₂[√(1 + y 0 - t ^ 2) / 2, y 1 / 2, y 2 / 2])

theorem offset_ofOffset (h : t ^ 2 ≤ 1 + y 0) : offset (ofOffset t y) = y := by
  have h1 := Real.sq_sqrt (sub_nonneg.2 h)
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show t ^ 2 + 4 * (√(1 + y 0 - t ^ 2) / 2) ^ 2 - 1 = y 0
    linear_combination h1
  · exact mul_div_cancel₀ (y 1) two_ne_zero
  · exact mul_div_cancel₀ (y 2) two_ne_zero

theorem spread_ofOffset (h : t ^ 2 ≤ 1 + y 0) : spread (ofOffset t y) = ‖y‖ ^ 2 := by
  rw [← norm_offset_sq, offset_ofOffset h]

theorem side_ofOffset (h : t ^ 2 ≤ 1 + y 0) :
    side (ofOffset t y) = √(1 + y 0 - t ^ 2) / √(1 + y 0) := by
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => 1 + y 0) (offset_ofOffset h)
  have h2 : (ofOffset t y).1 ^ 2 + 4 * (ofOffset t y).2 0 ^ 2 = 1 + y 0 := by
    refine Eq.trans ?_ h1
    exact (add_sub_cancel _ _).symm
  rw [side, h2]
  exact congrArg (· / _) (mul_div_cancel₀ _ two_ne_zero)

theorem sq_apply_le (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : y i ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y i) 2

theorem add_apply_pos (h : ‖y‖ ^ 2 < 1 / 2) : 0 < 1 + y 0 := by
  nlinarith [sq_apply_le y 0]

/-- The three-space as a ball. -/
def shrink (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (√(8 + 2 * ‖z‖ ^ 2))⁻¹ • z

theorem norm_shrink_sq (z : EuclideanSpace ℝ (Fin 3)) :
    ‖shrink z‖ ^ 2 = ‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2) := by
  rw [shrink, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), inv_mul_eq_div]

theorem norm_shrink_sq_lt (z : EuclideanSpace ℝ (Fin 3)) : ‖shrink z‖ ^ 2 < 1 / 2 := by
  rw [norm_shrink_sq, div_lt_iff₀ (by positivity)]
  linarith

/-- The coordinates of the points of the plane. -/
theorem slide_shrink (hz : z ≠ 0) : slide (ofOffset 0 (shrink z)) = z := by
  have h1 := add_apply_pos (norm_shrink_sq_lt z)
  have h2 : (0 : ℝ) ^ 2 ≤ 1 + shrink z 0 := by
    rw [zero_pow two_ne_zero]
    exact h1.le
  have h3 : 0 < ‖z‖ ^ 2 := by
    have := norm_pos_iff.2 hz
    positivity
  have h4 : 1 - 2 * (‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2)) = 8 / (8 + 2 * ‖z‖ ^ 2) := by
    field_simp
    ring
  have h5 : 8 * (‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2)) / (8 / (8 + 2 * ‖z‖ ^ 2)) = ‖z‖ ^ 2 := by
    field_simp
  rw [slide, side_ofOffset h2, spread_ofOffset h2, offset_ofOffset h2, zero_pow two_ne_zero,
    sub_zero, div_self (Real.sqrt_pos.2 h1).ne', one_mul, norm_shrink_sq, reach, h4, h5, ← sub_div,
    ← Real.log_div h3.ne' (by positivity), div_div_cancel₀ h3.ne', ← Real.log_sqrt (by positivity),
    Real.exp_log (Real.sqrt_pos.2 (by positivity)), shrink, smul_inv_smul₀ (by positivity)]

/-- The points of the handle over the middle. -/
theorem exists_slide_eq (h : 1 ≤ ‖z‖) (h' : ‖z‖ ≤ 2) : ∃ p ∈ tube, slide p = z := by
  have hz : ‖z‖ ≠ 0 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = ‖z‖⁻¹ • z := ⟨_, rfl⟩
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
  have hn0 : |n 0| ≤ 1 := hn1 ▸ PiLp.norm_apply_le n 0
  let c (t : ℝ) := √(1 / 4 - depth t)
  have hc2 (t : ℝ) : c t ^ 2 = 1 / 4 - depth t := Real.sq_sqrt (by linarith [depth_le t])
  have hc (t : ℝ) : 0 < c t := Real.sqrt_pos.2 (by linarith [depth_le t])
  have hc' (t : ℝ) : c t ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [depth_nonneg t]
  have hcn (t : ℝ) : 1 / 2 ≤ 1 + c t * n 0 := by
    have := abs_le.1 hn0
    nlinarith [hc t, hc' t]
  have hy (t : ℝ) : ‖c t • n‖ ^ 2 = 1 / 4 - depth t := by
    rw [norm_smul, hn1, mul_one, Real.norm_eq_abs, sq_abs, hc2]
  set T := √(1 + c 1 * n 0) with hT
  have hT2 : T ^ 2 = 1 + c 1 * n 0 := Real.sq_sqrt (by linarith [hcn 1])
  have hT0 : 1 / 2 ≤ T := Real.le_sqrt_of_sq_le (by linarith [hcn 1])
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : t ^ 2 ≤ 1 + (c t • n) 0 := by
    show t ^ 2 ≤ 1 + c t * n 0
    rcases le_or_gt (1 / 2) t with h1 | h1
    · have h2 : c t = c 1 := by
        simp only [c, depth_of_half_le h1, depth_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      rw [h2, ← hT2]
      exact pow_le_pow_left₀ ht.1 ht.2 2
    · nlinarith [hcn t, ht.1]
  have hγ (t : ℝ) (ht : t ∈ Icc 0 T) : ofOffset t (c t • n) ∈ tube ∧
      spread (ofOffset t (c t • n)) = 1 / 4 - depth t := by
    have h1 := (spread_ofOffset (hle t ht)).trans (hy t)
    exact ⟨⟨level_eq_zero ht.1 h1, h1.trans_lt (by linarith [depth_nonneg t])⟩, h1⟩
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < spread (ofOffset t (c t • n)) :=
    (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread (hγ t ht).1.1)
  have hcc : Continuous fun t => ofOffset t (c t • n) := by
    have h1 : Continuous c := (continuous_const.sub continuous_depth).sqrt
    refine continuous_id.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact ((continuous_const.add (h1.mul continuous_const)).sub
        (continuous_pow 2)).sqrt.div_const 2
    · exact (h1.mul continuous_const).div_const 2
    · exact (h1.mul continuous_const).div_const 2
  have hcont : ContinuousOn (fun t => ‖slide (ofOffset t (c t • n))‖) (Icc 0 T) := fun t ht =>
    (ContinuousAt.comp (f := fun t => ofOffset t (c t • n)) (contDiffAt_slide (hpos t ht)
      (hγ t ht).1.2).continuousAt hcc.continuousAt).norm.continuousWithinAt
  have h0 : ‖slide (ofOffset 0 (c 0 • n))‖ = 2 := by
    have h1 : ‖(2 : ℝ) • n‖ = 2 := by rw [norm_smul, hn1, mul_one, Real.norm_two]
    have h2 : c 0 • n = shrink ((2 : ℝ) • n) := by
      rw [shrink, h1, smul_smul]
      congr 1
      simp only [c, depth_of_nonpos le_rfl]
      rw [show (1 / 4 - 0 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (8 + 2 * 2 ^ 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h2, slide_shrink (norm_ne_zero_iff.1 (by rw [h1]; exact two_ne_zero)), h1]
  have h1 : ‖slide (ofOffset T (c T • n))‖ = 1 := by
    have h1 : T ∈ Icc 0 T := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hT0, le_rfl⟩
    have h2 : 1 + (c T • n) 0 - T ^ 2 = 0 := by
      simp only [hT2, c, depth_of_half_le hT0, depth_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact sub_self _
    rw [norm_slide (hpos T h1), side_ofOffset (hle T h1), h2, Real.sqrt_zero, zero_div, zero_mul,
      Real.exp_zero]
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc' ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hT0) hcont
    ⟨h1.trans_le h, h'.trans h0.ge⟩
  refine ⟨_, (hγ t ht).1, ?_⟩
  simp only [norm_slide (hpos t ht)] at h2
  rw [slide_eq (hpos t ht), h2, offset_ofOffset (hle t ht), (hγ t ht).2, inv_smul_smul₀ (hc t).ne',
    hn, smul_inv_smul₀ hz]

/-- The reflection of the handle, which exchanges its ends. -/
def reflect (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (p.1, !₂[-p.2 0, p.2 1, p.2 2])

theorem offset_reflect (p : ℝ × EuclideanSpace ℝ (Fin 3)) : offset (reflect p) = offset p :=
  PiLp.ext fun i => by fin_cases i <;> simp [offset, reflect]

theorem spread_reflect (p : ℝ × EuclideanSpace ℝ (Fin 3)) : spread (reflect p) = spread p := by
  rw [← norm_offset_sq, offset_reflect, norm_offset_sq]

theorem reflect_mem_tube (hp : p ∈ tube) : reflect p ∈ tube := by
  refine ⟨?_, (spread_reflect p).trans_lt hp.2⟩
  rw [level, bump, spread_reflect]
  exact hp.1

theorem slide_reflect (h : 0 < spread p) :
    slide (reflect p) = EuclideanGeometry.inversion 0 1 (slide p) := by
  have h1 : side (reflect p) = -side p := by simp [side, reflect, neg_div]
  have h2 {a : ℝ} (ha : a ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) : a⁻¹ • w = (1 / a) ^ 2 • a • w := by
    rw [smul_smul, one_div, sq, inv_mul_cancel_right₀ ha]
  rw [EuclideanGeometry.inversion, dist_zero_right, norm_slide h, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, slide_eq (by rwa [spread_reflect]), slide_eq h, h1, spread_reflect,
    offset_reflect, neg_mul, Real.exp_neg]
  exact h2 (Real.exp_ne_zero _) _

/-- **The coordinates of the handle** are onto. -/
theorem image_slide : slide '' tube = {0}ᶜ := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine norm_ne_zero_iff.1 ?_
    rw [norm_slide ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread hp.1))]
    exact Real.exp_ne_zero _
  · have h1 (z : EuclideanSpace ℝ (Fin 3)) (h : 1 ≤ ‖z‖) : ∃ p ∈ tube, slide p = z := by
      rcases le_or_gt ‖z‖ 2 with h2 | h2
      · exact exists_slide_eq h h2
      · have h3 : spread (ofOffset 0 (shrink z)) = ‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2) := by
          rw [spread_ofOffset (by simpa using (add_apply_pos (norm_shrink_sq_lt z)).le),
            norm_shrink_sq]
        refine ⟨_, ⟨level_eq_zero_of_le rfl ?_, ?_⟩, slide_shrink (norm_pos_iff.1 (by linarith))⟩
        · rw [h3, le_div_iff₀ (by positivity)]
          nlinarith
        · rw [h3, div_lt_iff₀ (by positivity)]
          linarith
    rcases le_or_gt 1 ‖z‖ with h | h
    · exact h1 z h
    · obtain ⟨p, hp, h2⟩ := h1 (EuclideanGeometry.inversion 0 1 z) (by
        rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, one_pow, dist_zero_right]
        exact (one_le_div (norm_pos_iff.2 hz)).2 h.le)
      refine ⟨_, reflect_mem_tube hp, ?_⟩
      rw [slide_reflect ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread hp.1)), h2,
        EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- **The inverse of the coordinates** is smooth. -/
theorem contDiffOn_invFunOn_slide : ContDiffOn ℝ ∞ (Function.invFunOn slide tube) {0}ᶜ := by
  rw [← image_slide]
  rintro _ ⟨p, hp, rfl⟩
  have hσ : 0 < spread p := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread hp.1)
  have h1 : ContDiffAt ℝ ∞ (fun p => (level p, slide p)) p :=
    contDiff_level.contDiffAt.prodMk (contDiffAt_slide hσ hp.2)
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun p => (level p, slide p)) p).toLinearMap
    ((injective_iff_map_eq_zero _).2 fun v hv => by
      have h3 := DifferentiableAt.fderiv_prodMk (contDiff_level.differentiable (by simp) p)
        ((contDiffAt_slide hσ hp.2).differentiableAt (by simp))
      have h4 : (fderiv ℝ level p v, fderiv ℝ slide p v) = 0 :=
        (congrArg (fun L : _ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L v) h3).symm.trans hv
      exact eq_zero_of_fderiv hp (congrArg Prod.fst h4)
        (congrArg Prod.snd h4))).toContinuousLinearEquiv
  have h3 : HasFDerivAt (fun p => (level p, slide p)) (L : _ →L[ℝ] _) p := h2
  have h4 := h1.to_localInverse h3 (by simp)
  have h5 := h1.localInverse_apply_image h3 (by simp)
  have h6 := (h1.hasStrictFDerivAt' h3 (by simp)).eventually_right_inverse
  rw [show level p = 0 from hp.1] at h4 h5 h6
  have h7 : ContDiffAt ℝ ∞ (fun z => h1.localInverse h3 (by simp) ((0 : ℝ), z)) (slide p) :=
    h4.comp (slide p) (contDiffAt_const.prodMk contDiffAt_id)
  refine (h7.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds h6,
    h7.continuousAt.preimage_mem_nhds ((isOpen_lt contDiff_spread.continuous
      continuous_const).mem_nhds (h5.symm ▸ hp.2))] with z h8 h9
  have h10 : h1.localInverse h3 (by simp) ((0 : ℝ), z) ∈ tube := ⟨congrArg Prod.fst h8, h9⟩
  have h11 : slide (h1.localInverse h3 (by simp) ((0 : ℝ), z)) = z := congrArg Prod.snd h8
  exact injOn_slide (Function.invFunOn_mem ⟨_, h10, h11⟩) h10
    ((Function.invFunOn_eq ⟨_, h10, h11⟩).trans h11.symm)

end FurtherProofs.InstantonKnot.Handle
