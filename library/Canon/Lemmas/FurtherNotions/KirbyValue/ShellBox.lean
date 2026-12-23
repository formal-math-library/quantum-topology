/-
Coordinates on the part of a shell over a cone.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Coupons

/-!
# Boxes over a shell

The part of a shell round the origin that lies over a square of directions, upwards or downwards,
has coordinates in which radial lines are vertical, the plane of the picture is the middle plane of
the cube and vectors to the viewer point in the first direction.  The inversion in the unit sphere,
followed by the reflection with which the second foot of a handle is attached, is a half turn in
these coordinates.

## Main definitions

* `FurtherNotions.RelativeHandlebody.boxDirection`: the directions.
* `FurtherNotions.RelativeHandlebody.shellBox`: the coordinates.

## Main results

* `FurtherNotions.RelativeHandlebody.injective_shellBox`,
  `FurtherNotions.RelativeHandlebody.image_shellBox`: the part of the shell.
* `FurtherNotions.RelativeHandlebody.det3_fderiv_shellBox_pos`: the coordinates have the orientation of
  the picture.
* `FurtherNotions.RelativeHandlebody.mirror_invert_shellBox`: the half turn.
-/

open Set Function Metric RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A vector over the square of directions, upwards for `top = true` and downwards for
`top = false`. -/
def boxVector (top : Bool) (q : ℝ × ℝ) : Space :=
  !₂[4 * q.2 - 2, 2 - 4 * q.1, outward top]

/-- The unit vectors over the square of directions. -/
def boxDirection (top : Bool) (q : ℝ × ℝ) : Space :=
  (√((4 * q.2 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1))⁻¹ • boxVector top q

/-- The radii between `a` and `b`, with equal ratios over equal steps. -/
def boxRadius (a b z : ℝ) : ℝ :=
  Real.exp ((1 - z) * Real.log a + z * Real.log b)

/-- The coordinates of the part over the directions `boxDirection top` of the shell between the
spheres of radius `a` and `b`.  The third coordinate grows upwards: the bottom face of the cube lies
on the sphere of radius `a` for `top = true` and on the sphere of radius `b` for `top = false`. -/
def shellBox (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  (if top then boxRadius a b q.2.2 else boxRadius b a q.2.2) • boxDirection top (q.1, q.2.1)

variable {top : Bool} {a b : ℝ} {q : ℝ × ℝ × ℝ}

/-- The length of a vector over the square of directions. -/
theorem norm_boxVector (top : Bool) (q : ℝ × ℝ) :
    ‖boxVector top q‖ = √((4 * q.2 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [boxVector, Real.norm_eq_abs, sq_abs]
  congr 1
  show (4 * q.2 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + outward top ^ 2 = _
  rw [sq (outward top), outward_mul_self]

/-- The vectors over the square of directions have positive length. -/
theorem sqrt_box_pos (q : ℝ × ℝ) : 0 < √((4 * q.2 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1) :=
  Real.sqrt_pos.2 (by positivity)

/-- The vectors `boxDirection` have length one. -/
theorem norm_boxDirection (top : Bool) (q : ℝ × ℝ) : ‖boxDirection top q‖ = 1 := by
  rw [boxDirection, norm_smul, norm_boxVector, norm_inv, Real.norm_of_nonneg (sqrt_box_pos q).le,
    inv_mul_cancel₀ (sqrt_box_pos q).ne']

/-- The radii are positive. -/
theorem boxRadius_pos (a b z : ℝ) : 0 < boxRadius a b z :=
  Real.exp_pos _

/-- At the height zero the radius is `a`. -/
theorem boxRadius_zero (ha : 0 < a) (b : ℝ) : boxRadius a b 0 = a := by
  simp [boxRadius, Real.exp_log ha]

/-- At the height one the radius is `b`. -/
theorem boxRadius_one (a : ℝ) (hb : 0 < b) : boxRadius a b 1 = b := by
  simp [boxRadius, Real.exp_log hb]

/-- The inverses of the radii between `a` and `b` are the radii between the inverses of `b` and
`a`. -/
theorem inv_boxRadius (a b z : ℝ) : (boxRadius a b z)⁻¹ = boxRadius b⁻¹ a⁻¹ (1 - z) := by
  rw [boxRadius, boxRadius, ← Real.exp_neg, Real.log_inv, Real.log_inv]
  congr 1
  ring

/-- The radii from `b` to `a` are those from `a` to `b` in the other order. -/
theorem boxRadius_comm (a b z : ℝ) : boxRadius a b z = boxRadius b a (1 - z) := by
  rw [boxRadius, boxRadius]
  congr 1
  ring

/-- The radii grow with the height when `a` is smaller than `b`. -/
theorem strictMono_boxRadius (ha : 0 < a) (hab : a < b) : StrictMono (boxRadius a b) := by
  intro x y hxy
  refine Real.exp_lt_exp.2 ?_
  have := Real.log_lt_log ha hab
  nlinarith

/-- The radius changes in proportion to itself. -/
theorem hasDerivAt_boxRadius (a b z : ℝ) :
    HasDerivAt (boxRadius a b) (boxRadius a b z * (Real.log b - Real.log a)) z := by
  have h : HasDerivAt (fun z : ℝ => (1 - z) * Real.log a + z * Real.log b)
      (-1 * Real.log a + 1 * Real.log b) z :=
    (((hasDerivAt_id z).const_sub 1).mul_const _).add ((hasDerivAt_id z).mul_const _)
  refine h.exp.congr_deriv ?_
  show _ = Real.exp _ * _
  ring

/-- The radius depends smoothly on the height. -/
theorem contDiff_boxRadius (a b : ℝ) : ContDiff ℝ ∞ (boxRadius a b) := by
  unfold boxRadius
  fun_prop

/-- Every radius is the radius at some height. -/
theorem exists_boxRadius_eq (ha : 0 < a) (hab : a < b) {r : ℝ} (hr : 0 < r) :
    ∃ z, boxRadius a b z = r := by
  have h : Real.log b - Real.log a ≠ 0 := (sub_pos.2 (Real.log_lt_log ha hab)).ne'
  refine ⟨(Real.log r - Real.log a) / (Real.log b - Real.log a), ?_⟩
  rw [boxRadius, ← Real.exp_log hr]
  congr 1
  rw [Real.log_exp]
  field_simp
  ring

/-- The vectors over the square depend smoothly on its points. -/
theorem contDiff_boxVector (top : Bool) : ContDiff ℝ ∞ (boxVector top) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul contDiff_snd).sub contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul contDiff_fst)
  · exact contDiff_const

/-- The unit vectors over the square depend smoothly on its points. -/
theorem contDiff_boxDirection (top : Bool) : ContDiff ℝ ∞ (boxDirection top) := by
  refine ContDiff.smul (ContDiff.inv (ContDiff.sqrt (by fun_prop) fun q => ?_) fun q => ?_)
    (contDiff_boxVector top)
  · positivity
  · exact (sqrt_box_pos q).ne'

/-- The coordinates of the shell are smooth. -/
theorem contDiff_shellBox (top : Bool) (a b : ℝ) : ContDiff ℝ ∞ (shellBox top a b) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxDirection top (q.1, q.2.1) :=
    (contDiff_boxDirection top).comp (contDiff_fst.prodMk contDiff_snd.fst)
  cases top
  · exact ((contDiff_boxRadius b a).comp contDiff_snd.snd).smul h
  · exact ((contDiff_boxRadius a b).comp contDiff_snd.snd).smul h

/-- The distance of a point of the shell from the centre is the radius at its third coordinate. -/
theorem norm_shellBox : ‖shellBox top a b q‖ =
    if top then boxRadius a b q.2.2 else boxRadius b a q.2.2 := by
  rw [shellBox, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg]
  split_ifs <;> exact (boxRadius_pos _ _ _).le

/-- The first component of a vector over the square depends on the second coordinate of the
square. -/
theorem boxVector_zero (top : Bool) (q : ℝ × ℝ) : boxVector top q 0 = 4 * q.2 - 2 :=
  rfl

/-- The second component of a vector over the square depends on the first coordinate of the
square. -/
theorem boxVector_one (top : Bool) (q : ℝ × ℝ) : boxVector top q 1 = 2 - 4 * q.1 :=
  rfl

/-- The vectors over the square point upwards for `top = true` and downwards for `top = false`. -/
theorem boxVector_two (top : Bool) (q : ℝ × ℝ) : boxVector top q 2 = outward top :=
  rfl

/-- Positive multiples of vectors over the square determine the directions. -/
theorem eq_of_smul_boxVector_eq {r r' : ℝ} (hr : 0 < r) {q q' : ℝ × ℝ}
    (h : r • boxVector top q = r' • boxVector top q') : q = q' := by
  have h2 : r * outward top = r' * outward top := congrArg (fun v : Space => v 2) h
  obtain rfl : r = r' :=
    mul_right_cancel₀ (fun h => by simpa [h] using outward_mul_self top) h2
  have h' := smul_right_injective _ hr.ne' h
  have h0 := congrArg (fun v : Space => v 0) h'
  have h1 := congrArg (fun v : Space => v 1) h'
  simp only [boxVector_zero, boxVector_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- Different places have different points of the shell. -/
theorem injective_shellBox (top : Bool) (ha : 0 < a) (hab : a < b) :
    Injective (shellBox top a b) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h1 := congrArg norm h
  rw [norm_shellBox, norm_shellBox] at h1
  have hz : z = z' := by
    cases top
    · have h2 : boxRadius b a z = boxRadius b a z' := h1
      rw [boxRadius_comm b a, boxRadius_comm b a] at h2
      linarith [(strictMono_boxRadius ha hab).injective h2]
    · exact (strictMono_boxRadius ha hab).injective h1
  subst hz
  rw [shellBox, shellBox, boxDirection, boxDirection, smul_smul, smul_smul] at h
  have h2 := eq_of_smul_boxVector_eq (mul_pos (by split_ifs <;> exact boxRadius_pos _ _ _)
    (inv_pos.2 (sqrt_box_pos _))) h
  simp only [Prod.mk.injEq] at h2
  rw [h2.1, h2.2]

/-- Every vector above or below the plane through the centre has a direction over the square. -/
theorem exists_boxDirection_eq {v : Space} (hv : 0 < outward top * v 2) :
    ∃ q, ‖v‖ • boxDirection top q = v ∧ v 0 = (4 * q.2 - 2) * (outward top * v 2) ∧
      v 1 = (2 - 4 * q.1) * (outward top * v 2) := by
  set w := outward top * v 2 with hw
  have hw' : v 2 = w * outward top := by
    rw [hw]
    linear_combination -v 2 * outward_mul_self top
  set x := ((2 - v 1 / w) / 4, (v 0 / w + 2) / 4) with hx
  have hvx : w • boxVector top x = v := by
    ext i
    fin_cases i
    · show w * (4 * ((v 0 / w + 2) / 4) - 2) = v 0
      field_simp
      ring
    · show w * (2 - 4 * ((2 - v 1 / w) / 4)) = v 1
      field_simp
      ring
    · exact hw'.symm
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [boxDirection, ← norm_boxVector top x]
    nth_rw 1 [← hvx]
    rw [norm_smul, Real.norm_of_nonneg hv.le, smul_smul, mul_assoc, mul_inv_cancel₀, mul_one, hvx]
    rw [norm_boxVector]
    exact (sqrt_box_pos x).ne'
  · show v 0 = (4 * ((v 0 / w + 2) / 4) - 2) * w
    field_simp
    ring
  · show v 1 = (2 - 4 * ((2 - v 1 / w) / 4)) * w
    field_simp
    ring

/-- Every point above or below the plane through the centre has coordinates. -/
theorem exists_shellBox_eq (ha : 0 < a) (hab : a < b) {v : Space} (hv : 0 < outward top * v 2) :
    ∃ q, shellBox top a b q = v ∧ v 0 = (4 * q.2.1 - 2) * (outward top * v 2) ∧
      v 1 = (2 - 4 * q.1) * (outward top * v 2) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => by simp [h] at hv
  obtain ⟨x, hd, hx⟩ := exists_boxDirection_eq hv
  obtain ⟨z, hz⟩ : ∃ z, (if top then boxRadius a b z else boxRadius b a z) = ‖v‖ := by
    obtain ⟨z, hz⟩ := exists_boxRadius_eq ha hab hv0
    cases top
    · exact ⟨1 - z, by rw [if_neg (by simp), ← boxRadius_comm, hz]⟩
    · exact ⟨z, by rw [if_pos rfl, hz]⟩
  exact ⟨(x.1, x.2, z), by rw [shellBox, hz]; exact hd, hx⟩

/-- The factor between the points of the shell and the vectors over the square. -/
def boxFactor (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (if top then boxRadius a b q.2.2 else boxRadius b a q.2.2) *
    (√((4 * q.2.1 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1))⁻¹

/-- The factor between the points of the shell and the vectors over the square is positive. -/
theorem boxFactor_pos (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) : 0 < boxFactor top a b q :=
  mul_pos (by split_ifs <;> exact boxRadius_pos _ _ _) (inv_pos.2 (sqrt_box_pos (q.1, q.2.1)))

/-- A point of the shell is a positive multiple of a vector over the square. -/
theorem shellBox_eq_smul (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) :
    shellBox top a b q = boxFactor top a b q • boxVector top (q.1, q.2.1) := by
  rw [shellBox, boxDirection, smul_smul]
  rfl

/-- The factor is the height of the point of the shell, above or below the centre. -/
theorem outward_mul_shellBox (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) :
    outward top * shellBox top a b q 2 = boxFactor top a b q := by
  rw [shellBox_eq_smul]
  show outward top * (_ * outward top) = _
  linear_combination boxFactor top a b q * outward_mul_self top

/-- A point lies between the two spheres if and only if its third coordinate lies between zero and
one. -/
theorem norm_shellBox_mem_Icc_iff (ha : 0 < a) (hab : a < b) :
    ‖shellBox top a b q‖ ∈ Icc a b ↔ q.2.2 ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ z, boxRadius a b z ∈ Icc a b ↔ z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h0 := (strictMono_boxRadius ha hab).le_iff_le (a := 0) (b := z)
    have h1 := (strictMono_boxRadius ha hab).le_iff_le (a := z) (b := 1)
    rw [boxRadius_zero ha] at h0
    rw [boxRadius_one a (ha.trans hab)] at h1
    exact and_congr h0 h1
  rw [norm_shellBox]
  cases top
  · rw [if_neg (by simp), boxRadius_comm, h]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · rw [if_pos rfl, h]

/-- The part of the shell. -/
theorem image_shellBox (top : Bool) (ha : 0 < a) (hab : a < b) :
    shellBox top a b '' Icc 0 1 = {v | |v 0| ≤ 2 * (outward top * v 2) ∧
      |v 1| ≤ 2 * (outward top * v 2) ∧ ‖v‖ ∈ Icc a b} := by
  have key : ∀ {w x : ℝ}, 0 < w → (|(4 * x - 2) * w| ≤ 2 * w ↔ x ∈ Icc (0 : ℝ) 1) :=
    fun {w x} hw => by
      rw [abs_mul, abs_of_pos hw, mul_le_mul_iff_left₀ hw, abs_le]
      exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have key' : ∀ q, (|shellBox top a b q 0| ≤ 2 * (outward top * shellBox top a b q 2) ∧
      |shellBox top a b q 1| ≤ 2 * (outward top * shellBox top a b q 2) ∧
      ‖shellBox top a b q‖ ∈ Icc a b) ↔ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun q => by
    have e0 : shellBox top a b q 0 = (4 * q.2.1 - 2) * boxFactor top a b q := by
      rw [shellBox_eq_smul, mul_comm]
      rfl
    have e1 : |shellBox top a b q 1| = |(4 * q.1 - 2) * boxFactor top a b q| := by
      rw [shellBox_eq_smul, ← abs_neg]
      congr 1
      show -(boxFactor top a b q * (2 - 4 * q.1)) = _
      ring
    rw [norm_shellBox_mem_Icc_iff ha hab, outward_mul_shellBox, e0, e1,
      key (boxFactor_pos _ _ _ _), key (boxFactor_pos _ _ _ _)]
    exact ⟨fun h => ⟨⟨h.2.1.1, h.1.1, h.2.2.1⟩, h.2.1.2, h.1.2, h.2.2.2⟩,
      fun h => ⟨⟨h.1.2.1, h.2.2.1⟩, ⟨h.1.1, h.2.1⟩, h.1.2.2, h.2.2.2⟩⟩
  ext v
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key' q).2 hq
  · intro hv
    have h2 : 0 < outward top * v 2 := by
      refine lt_of_le_of_ne (by linarith [abs_nonneg (v 0), hv.1]) fun h => ?_
      have h0 : v 0 = 0 := abs_nonpos_iff.1 (hv.1.trans (by rw [← h, mul_zero]))
      have h1 : v 1 = 0 := abs_nonpos_iff.1 (hv.2.1.trans (by rw [← h, mul_zero]))
      have h2 : v 2 = 0 := by
        linear_combination -v 2 * outward_mul_self top - outward top * h
      have h3 : v = 0 := by
        ext i
        fin_cases i <;> assumption
      have := hv.2.2.1
      rw [h3, norm_zero] at this
      exact this.not_gt ha
    obtain ⟨q, rfl, -⟩ := exists_shellBox_eq ha hab h2
    exact ⟨q, (key' q).1 hv, rfl⟩

/-- The reflection in the first component of space reverses the second coordinate of the square. -/
theorem mirror_boxDirection (top : Bool) (q : ℝ × ℝ) :
    mirror true (boxDirection top q) = boxDirection top (q.1, 1 - q.2) := by
  have h : mirror true (boxVector top q) = boxVector top (q.1, 1 - q.2) := by
    ext i
    fin_cases i
    · show -(4 * q.2 - 2) = 4 * (1 - q.2) - 2
      ring
    · rfl
    · rfl
  rw [boxDirection, boxDirection, mirror_smul, h]
  congr 4
  ring

/-- The inversion in the unit sphere keeps the direction and inverts the radius. -/
theorem invert_smul_boxDirection {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) :
    invert (r • boxDirection top q) = r⁻¹ • boxDirection top q := by
  rw [invert, EuclideanGeometry.inversion, dist_zero_right, norm_smul, norm_boxDirection, mul_one,
    Real.norm_of_nonneg hr.le, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]
  congr 1
  field_simp

/-- **The half turn.**  Points that are identified in the front boundary have coordinates that
differ by a half turn. -/
theorem mirror_invert_shellBox (top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) :
    mirror true (invert (shellBox top a b q)) =
      shellBox top b⁻¹ a⁻¹ (q.1, 1 - q.2.1, 1 - q.2.2) := by
  cases top
  · exact (congrArg _ (invert_smul_boxDirection (boxRadius_pos _ _ _) _)).trans <| by
      rw [mirror_smul, mirror_boxDirection, inv_boxRadius]
      rfl
  · exact (congrArg _ (invert_smul_boxDirection (boxRadius_pos _ _ _) _)).trans <| by
      rw [mirror_smul, mirror_boxDirection, inv_boxRadius]
      rfl

/-- The factor depends smoothly on the coordinates. -/
theorem contDiff_boxFactor (top : Bool) (a b : ℝ) : ContDiff ℝ ∞ (boxFactor top a b) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (√((4 * q.2.1 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1))⁻¹ :=
    ContDiff.inv (ContDiff.sqrt (by fun_prop) fun q => by positivity)
      fun q => (sqrt_box_pos (q.1, q.2.1)).ne'
  cases top
  · exact ((contDiff_boxRadius b a).comp contDiff_snd.snd).mul h
  · exact ((contDiff_boxRadius a b).comp contDiff_snd.snd).mul h

/-- The differential of the coordinates. -/
theorem fderiv_shellBox (top : Bool) (a b : ℝ) (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ (shellBox top a b) q w = boxFactor top a b q • !₂[4 * w.2.1, -(4 * w.1), 0] +
      fderiv ℝ (boxFactor top a b) q w • boxVector top (q.1, q.2.1) := by
  have hbd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxVector top (q.1, q.2.1) :=
    (contDiff_boxVector top).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hv : fderiv ℝ (fun q : ℝ × ℝ × ℝ => boxVector top (q.1, q.2.1)) q w =
      !₂[4 * w.2.1, -(4 * w.1), 0] := by
    have h := fun i => (hasFDerivWithinAt_euclidean.1
      (hbd.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt
        Filter.univ_mem
    ext i
    fin_cases i
    · exact DFunLike.congr_fun
        ((h 0).unique ((hasFDerivAt_snd.fst.const_mul 4).sub_const 2)) w
    · exact DFunLike.congr_fun ((h 1).unique ((hasFDerivAt_fst.const_mul 4).const_sub 2)) w
    · exact DFunLike.congr_fun ((h 2).unique (hasFDerivAt_const (outward top) q)) w
  have h := ((contDiff_boxFactor top a b).differentiable (by simp) q).hasFDerivAt.smul
    (hbd.differentiable (by simp) q).hasFDerivAt
  rw [← hv]
  exact DFunLike.congr_fun (HasFDerivAt.fderiv (h.congr_of_eventuallyEq
    (.of_forall fun q => shellBox_eq_smul top a b q))) w

/-- The third coordinate grows upwards. -/
theorem fderiv_boxFactor_mul_outward_pos (top : Bool) (ha : 0 < a) (hab : a < b)
    (q : ℝ × ℝ × ℝ) : 0 < fderiv ℝ (boxFactor top a b) q (0, 0, 1) * outward top := by
  have hl : HasDerivAt (fun t : ℝ => (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
    (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ q.2.1).prodMk (hasDerivAt_id _))
  have h : HasDerivAt (fun t : ℝ => boxFactor top a b (q.1, q.2.1, t))
      (fderiv ℝ (boxFactor top a b) q (0, 0, 1)) q.2.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q.1, q.2.1, t)) q.2.2
      ((contDiff_boxFactor top a b).differentiable (by simp) q).hasFDerivAt hl
  have hn := inv_pos.2 (sqrt_box_pos (q.1, q.2.1))
  have hab' := sub_pos.2 (Real.log_lt_log ha hab)
  have key : ∀ a b : ℝ, HasDerivAt (fun t => boxRadius a b t *
      (√((4 * q.2.1 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1))⁻¹) _ q.2.2 := fun a b =>
    (hasDerivAt_boxRadius a b q.2.2).mul_const _
  cases top
  · rw [h.unique (key b a), show outward false = -1 by simp [outward]]
    exact (mul_pos (mul_pos (boxRadius_pos b a q.2.2) hab') hn).trans_eq (by ring)
  · rw [h.unique (key a b), show outward true = 1 by simp [outward]]
    exact (mul_pos (mul_pos (boxRadius_pos a b q.2.2) hab') hn).trans_eq (by ring)

/-- The coordinates have the orientation of the picture. -/
theorem det3_fderiv_shellBox_pos (top : Bool) (ha : 0 < a) (hab : a < b) (q : ℝ × ℝ × ℝ) :
    let D := fun w => fderiv ℝ (shellBox top a b) q w
    0 < det3 (-D (1, 0, 0) 1, D (1, 0, 0) 0, D (1, 0, 0) 2)
      (-D (0, 1, 0) 1, D (0, 1, 0) 0, D (0, 1, 0) 2)
      (-D (0, 0, 1) 1, D (0, 0, 1) 0, D (0, 0, 1) 2) := by
  intro D
  set c := boxFactor top a b
  have hD := fderiv_shellBox top a b q
  have h3 := fderiv_boxFactor_mul_outward_pos top ha hab q
  have hc0 : 0 < c q := boxFactor_pos top a b q
  have e0 : ∀ w, D w 0 = c q * (4 * w.2.1) + fderiv ℝ c q w * (4 * q.2.1 - 2) := fun w =>
    congrArg (fun v : Space => v 0) (hD w)
  have e1 : ∀ w, D w 1 = c q * -(4 * w.1) + fderiv ℝ c q w * (2 - 4 * q.1) := fun w =>
    congrArg (fun v : Space => v 1) (hD w)
  have e2 : ∀ w, D w 2 = c q * 0 + fderiv ℝ c q w * outward top := fun w =>
    congrArg (fun v : Space => v 2) (hD w)
  simp only [det3, e0, e1, e2]
  generalize fderiv ℝ c q (1, 0, 0) = s1
  generalize fderiv ℝ c q (0, 1, 0) = s2
  generalize fderiv ℝ c q (0, 0, 1) = s3 at h3 ⊢
  have := mul_pos (mul_pos hc0 hc0) h3
  linear_combination 16 * this

end FurtherNotions.RelativeHandlebody

end
