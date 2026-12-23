/-
The closed 3-ball, drawn in the cube with its boundary sphere on the top face.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.FurtherTheory.DualBall.Cone
import Canon.Lemmas.FurtherTheory.DualSphere.Drawing
import Canon.Lemmas.Manifold.SphereCone

/-!
# The 3-ball, drawn in the cube

The points of a model of the unit ball are drawn in the cube by polar coordinates: the height is the
distance from the middle, and the square below shows the directions by a stereographic projection.
The middle itself has no place in such a drawing.  So the ball is sheared before, near a plane
through the middle; off this plane the boundary sphere lies on the top face, and the drawing is a
product with the collar there.

## Main definitions and results

* `FurtherTheory.DualBall.draw`: the point of the cube at which a point of the ball is drawn.
* `FurtherTheory.DualBall.undraw`: its inverse, defined on the whole of space.
* `FurtherTheory.DualBall.nhd`, `FurtherTheory.DualBall.chart`: the embedding of an open part of the
  cube in the ball.
* `FurtherTheory.DualBall.endPoint`: the point of the top face at which a marked point of the sphere
  is drawn; `FurtherTheory.DualBall.isProductEnd_endPoint`: the embedding is a product there.
* `FurtherTheory.DualBall.top`: the points of the top face at which marked points are drawn, as a
  boundary of ribbon diagrams.
-/

open scoped Manifold ContDiff Topology
open BordismB CGP RibbonGraphB Set Filter
open Knot (coords3 coords3_apply coords3_injective)
open Skein (ofCoords3 ofCoords3_apply coords3_ofCoords3 ofCoords3_coords3)
open FurtherTheory.DualSphere (stay contDiff_stay stay_of_le stay_pos)

noncomputable section

namespace FurtherTheory.DualBall

/-! ### The shear -/

/-- A smooth function that is `1/4` for `|t| ≤ 3/20` and `0` for `|t| ≥ 1/4`. -/
def rise (t : ℝ) : ℝ := Real.smoothTransition ((1 / 16 - t ^ 2) * 25) / 4

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)).div_const 4

theorem rise_nonneg (t : ℝ) : 0 ≤ rise t := div_nonneg (Real.smoothTransition.nonneg _) zero_le_four

theorem rise_of_abs_le {t : ℝ} (h : |t| ≤ 3 / 20) : rise t = 1 / 4 := by
  have h1 : t ^ 2 ≤ 9 / 400 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  rw [rise, Real.smoothTransition.one_of_one_le (by linarith)]

theorem rise_of_le_abs {t : ℝ} (h : 1 / 4 ≤ |t|) : rise t = 0 := by
  have h1 : 1 / 16 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith
  rw [rise, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem deriv_rise_of_abs_lt {t : ℝ} (h : |t| < 3 / 20) : deriv rise t = 0 := by
  have e : rise =ᶠ[𝓝 t] fun _ => 1 / 4 :=
    ((isOpen_lt continuous_abs continuous_const).eventually_mem h).mono fun s hs =>
      rise_of_abs_le (le_of_lt hs)
  rw [e.deriv_eq, deriv_const]

theorem deriv_rise_of_lt_abs {t : ℝ} (h : 1 / 4 < |t|) : deriv rise t = 0 := by
  have e : rise =ᶠ[𝓝 t] fun _ => 0 :=
    ((isOpen_lt continuous_const continuous_abs).eventually_mem h).mono fun s hs =>
      rise_of_le_abs (le_of_lt hs)
  rw [e.deriv_eq, deriv_const]

/-- The coordinates of a vector in the orthonormal frame `(2, 2, 1)/3`, `(2, -1, -2)/3`,
`(-1, 2, -2)/3`. -/
def toFrame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  frameMap (2 / 3, 2 / 3, -1 / 3) (2 / 3, -1 / 3, 2 / 3) (1 / 3, -2 / 3, -2 / 3)

/-- The vector with given coordinates in the frame of `FurtherTheory.DualBall.toFrame`. -/
def ofFrame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  frameMap (2 / 3, 2 / 3, 1 / 3) (2 / 3, -1 / 3, -2 / 3) (-1 / 3, 2 / 3, -2 / 3)

theorem toFrame_apply (x : ℝ × ℝ × ℝ) : toFrame x =
    ((2 * x.1 + 2 * x.2.1 + x.2.2) / 3, (2 * x.1 - x.2.1 - 2 * x.2.2) / 3,
      (-x.1 + 2 * x.2.1 - 2 * x.2.2) / 3) := by
  rw [toFrame, frameMap_apply]
  ext <;> simp <;> ring

theorem ofFrame_apply (y : ℝ × ℝ × ℝ) : ofFrame y =
    ((2 * y.1 + 2 * y.2.1 - y.2.2) / 3, (2 * y.1 - y.2.1 + 2 * y.2.2) / 3,
      (y.1 - 2 * y.2.1 - 2 * y.2.2) / 3) := by
  rw [ofFrame, frameMap_apply]
  ext <;> simp <;> ring

theorem ofFrame_toFrame (x : ℝ × ℝ × ℝ) : ofFrame (toFrame x) = x := by
  rw [ofFrame_apply, toFrame_apply]
  ext <;> simp <;> ring

theorem toFrame_ofFrame (y : ℝ × ℝ × ℝ) : toFrame (ofFrame y) = y := by
  rw [ofFrame_apply, toFrame_apply]
  ext <;> simp <;> ring

/-- The square of the length `FurtherTheory.DualBall.length` of a vector. -/
def normSq (x : ℝ × ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

theorem length_sq (x : ℝ × ℝ × ℝ) : length x ^ 2 = normSq x :=
  Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem contDiff_normSq : ContDiff ℝ ∞ normSq :=
  ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
    ((contDiff_snd.comp contDiff_snd).pow 2)

theorem normSq_smul (c : ℝ) (x : ℝ × ℝ × ℝ) : normSq (c • x) = c ^ 2 * normSq x := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem normSq_ofFrame (y : ℝ × ℝ × ℝ) : normSq (ofFrame y) = normSq y := by
  rw [ofFrame_apply]
  simp only [normSq]
  ring

theorem normSq_toFrame (x : ℝ × ℝ × ℝ) : normSq (toFrame x) = normSq x := by
  rw [← normSq_ofFrame, ofFrame_toFrame]

/-- The coordinates of a point in the frame, with the third raised near the plane where the first
is `0`. -/
def shear (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := toFrame x + (0, 0, rise (toFrame x).1)

/-- The inverse of `FurtherTheory.DualBall.shear`. -/
def unshear (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := ofFrame (y - (0, 0, rise y.1))

theorem unshear_shear (x : ℝ × ℝ × ℝ) : unshear (shear x) = x := by
  simp [unshear, shear, ofFrame_toFrame]

theorem shear_unshear (y : ℝ × ℝ × ℝ) : shear (unshear y) = y := by
  simp [unshear, shear, toFrame_ofFrame]

theorem shear_of_le_abs {x : ℝ × ℝ × ℝ} (h : 1 / 4 ≤ |(toFrame x).1|) : shear x = toFrame x := by
  simp [shear, rise_of_le_abs h]

theorem unshear_of_le_abs {y : ℝ × ℝ × ℝ} (h : 1 / 4 ≤ |y.1|) : unshear y = ofFrame y := by
  rw [unshear, rise_of_le_abs h]
  exact congrArg ofFrame (sub_zero y)

theorem contDiff_shear : ContDiff ℝ ∞ shear :=
  toFrame.contDiff.add (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_rise.comp (contDiff_fst.comp toFrame.contDiff))))

theorem contDiff_unshear : ContDiff ℝ ∞ unshear :=
  ofFrame.contDiff.comp (contDiff_id.sub (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_rise.comp contDiff_fst))))

/-! ### Directions -/

/-- The unit vector that is drawn at the point `q` of the square: its stereographic projection from
`(0, 0, -1)` is `6 q - (3, 3)`. -/
def dir (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2)⁻¹ •
    (2 * (6 * q.1 - 3), 2 * (6 * q.2 - 3), 1 - (6 * q.1 - 3) ^ 2 - (6 * q.2 - 3) ^ 2)

theorem normSq_dir (q : ℝ × ℝ) : normSq (dir q) = 1 := by
  have h : 0 < 1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2 := by positivity
  simp only [normSq, dir, Prod.smul_mk, smul_eq_mul]
  field_simp
  ring

theorem contDiff_dir : ContDiff ℝ ∞ dir := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 6 * q.1 - 3 :=
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 6 * q.2 - 3 :=
    (contDiff_const.mul contDiff_snd).sub contDiff_const
  refine (((contDiff_const.add (h1.pow 2)).add (h2.pow 2)).inv fun q => ?_).smul
    ((contDiff_const.mul h1).prodMk ((contDiff_const.mul h2).prodMk
      ((contDiff_const.sub (h1.pow 2)).sub (h2.pow 2))))
  positivity

/-- The derivative of the direction, up to a multiple of the direction. -/
theorem exists_fderiv_dir (q v : ℝ × ℝ) : ∃ c : ℝ, fderiv ℝ dir q v =
    (1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2)⁻¹ •
      (12 * v.1, 12 * v.2, -(12 * (6 * q.1 - 3) * v.1 + 12 * (6 * q.2 - 3) * v.2)) + c • dir q := by
  have h := (contDiff_dir.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt v
  have h1 : HasDerivAt (fun s : ℝ => 6 * (q.1 + s * v.1) - 3) (6 * v.1) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).const_mul 6).sub_const 3
  have h2 : HasDerivAt (fun s : ℝ => 6 * (q.2 + s * v.2) - 3) (6 * v.2) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).const_mul 6).sub_const 3
  have h3 := (((h1.fun_pow 2).const_add 1).fun_add (h2.fun_pow 2))
  have h4 := (h1.const_mul 2).prodMk ((h2.const_mul 2).prodMk
    (((h1.fun_pow 2).const_sub 1).fun_sub (h2.fun_pow 2)))
  have hn : 0 < 1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2 := by positivity
  have h5 := (h3.fun_inv (by simpa using hn.ne')).fun_smul h4
  refine ⟨-(12 * (6 * q.1 - 3) * v.1 + 12 * (6 * q.2 - 3) * v.2) /
    (1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2), h.unique (h5.congr_deriv ?_)⟩
  simp only [dir, zero_mul, add_zero]
  ext <;> simp <;> field_simp <;> ring

theorem det3_fderiv_dir_pos (q : ℝ × ℝ) :
    0 < det3 (fderiv ℝ dir q (1, 0)) (fderiv ℝ dir q (0, 1)) (dir q) := by
  obtain ⟨a, ha⟩ := exists_fderiv_dir q (1, 0)
  obtain ⟨b, hb⟩ := exists_fderiv_dir q (0, 1)
  have hn : 0 < 1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2 := by positivity
  have e : det3 (fderiv ℝ dir q (1, 0)) (fderiv ℝ dir q (0, 1)) (dir q) =
      144 / (1 + (6 * q.1 - 3) ^ 2 + (6 * q.2 - 3) ^ 2) ^ 2 := by
    rw [ha, hb]
    simp only [det3, dir, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    field_simp
    ring
  rw [e]
  positivity

/-! ### The drawing -/

/-- The point of space that is drawn at `p`. -/
def undraw (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := unshear (p.2.2 • dir (p.1, p.2.1))

theorem contDiff_undraw : ContDiff ℝ ∞ undraw :=
  contDiff_unshear.comp ((contDiff_snd.comp contDiff_snd).smul
    (contDiff_dir.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))

/-- The drawing is an embedding above the bottom of the cube. -/
theorem injOn_undraw : InjOn undraw {p | 0 < p.2.2} := by
  rintro ⟨x, y, z⟩ (hz : 0 < z) ⟨x', y', z'⟩ (hz' : 0 < z') h
  have h1 : z • dir (x, y) = z' • dir (x', y') := by
    have := congrArg shear h
    rwa [undraw, undraw, shear_unshear, shear_unshear] at this
  have h3 : z = z' := by
    have := congrArg normSq h1
    rw [normSq_smul, normSq_smul, normSq_dir, normSq_dir, mul_one, mul_one] at this
    exact (sq_eq_sq₀ hz.le hz'.le).1 this
  subst h3
  have h4 := smul_right_injective _ hz.ne' h1
  have hn : 0 < 1 + (6 * x - 3) ^ 2 + (6 * y - 3) ^ 2 := by positivity
  have hn' : 0 < 1 + (6 * x' - 3) ^ 2 + (6 * y' - 3) ^ 2 := by positivity
  simp only [dir, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h4
  obtain ⟨e1, e2, e3⟩ := h4
  have e4 : (1 + (6 * x - 3) ^ 2 + (6 * y - 3) ^ 2)⁻¹ =
      (1 + (6 * x' - 3) ^ 2 + (6 * y' - 3) ^ 2)⁻¹ := by
    have a : ∀ u v : ℝ, (1 + u ^ 2 + v ^ 2)⁻¹ * (1 - u ^ 2 - v ^ 2) =
        2 * (1 + u ^ 2 + v ^ 2)⁻¹ - 1 := fun u v => by
      have : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
      field_simp
      ring
    rw [a, a] at e3
    linarith
  rw [e4] at e1 e2
  have e1' := mul_left_cancel₀ (inv_pos.2 hn').ne' e1
  have e2' := mul_left_cancel₀ (inv_pos.2 hn').ne' e2
  exact Prod.ext (by linarith) (Prod.ext (by linarith) rfl)

theorem fderiv_unshear (y w : ℝ × ℝ × ℝ) :
    fderiv ℝ unshear y w = ofFrame (w - (0, 0, deriv rise y.1 * w.1)) := by
  have h := ofFrame.hasFDerivAt.comp y ((hasFDerivAt_id y).sub ((hasFDerivAt_const (0 : ℝ) y).prodMk
    ((hasFDerivAt_const (0 : ℝ) y).prodMk ((contDiff_rise.differentiable (by simp)
      y.1).hasDerivAt.comp_hasFDerivAt y (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt))))
  exact DFunLike.congr_fun h.fderiv w

theorem fderiv_undraw (p v : ℝ × ℝ × ℝ) : fderiv ℝ undraw p v =
    fderiv ℝ unshear (p.2.2 • dir (p.1, p.2.1))
      (p.2.2 • fderiv ℝ dir (p.1, p.2.1) (v.1, v.2.1) + v.2.2 • dir (p.1, p.2.1)) := by
  have h1 := (contDiff_dir.differentiable (by simp) (p.1, p.2.1)).hasFDerivAt.comp p
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt)
  have h2 := (contDiff_unshear.differentiable (by simp) _).hasFDerivAt.comp p
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.smul h1)
  exact DFunLike.congr_fun h2.fderiv v

theorem det3_fderiv_undraw_pos {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    0 < det3 (fderiv ℝ undraw p (1, 0, 0)) (fderiv ℝ undraw p (0, 1, 0))
      (fderiv ℝ undraw p (0, 0, 1)) := by
  have h := det3_fderiv_dir_pos (p.1, p.2.1)
  rw [fderiv_undraw, fderiv_undraw, fderiv_undraw, det3_map]
  refine mul_pos ?_ ?_
  · simp only [fderiv_unshear, ofFrame_apply, det3, Prod.fst_sub, Prod.snd_sub]
    ring_nf
    norm_num
  · have e : fderiv ℝ dir (p.1, p.2.1) (0, 0) = 0 := map_zero _
    simp only [e, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      zero_mul, zero_add, one_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h ⊢
    have h2 := mul_pos (mul_pos hp hp) h
    refine h2.trans_eq ?_
    ring

/-- The distance from the origin, in a form that is smooth and positive everywhere. -/
def altitude (y : ℝ × ℝ × ℝ) : ℝ := √(stay (normSq y))

theorem contDiff_altitude : ContDiff ℝ ∞ altitude :=
  (contDiff_stay.comp contDiff_normSq).sqrt fun _ => (stay_pos _).ne'

theorem altitude_pos (y : ℝ × ℝ × ℝ) : 0 < altitude y := Real.sqrt_pos.2 (stay_pos _)

/-- The distance from the origin plus the third coordinate, in a form that is smooth and positive
everywhere. -/
def gap (y : ℝ × ℝ × ℝ) : ℝ := stay (altitude y + y.2.2)

theorem contDiff_gap : ContDiff ℝ ∞ gap :=
  contDiff_stay.comp (contDiff_altitude.add (contDiff_snd.comp contDiff_snd))

theorem gap_pos (y : ℝ × ℝ × ℝ) : 0 < gap y := stay_pos _

/-- The point of the cube at which the point `x` of space is drawn. -/
def draw (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (shear x).1 / (6 * gap (shear x)), 1 / 2 + (shear x).2.1 / (6 * gap (shear x)),
    altitude (shear x))

theorem contDiff_draw : ContDiff ℝ ∞ draw := by
  have h0 : ContDiff ℝ ∞ fun x => 6 * gap (shear x) :=
    contDiff_const.mul (contDiff_gap.comp contDiff_shear)
  have h1 : ∀ x, 6 * gap (shear x) ≠ 0 := fun x => (mul_pos (by norm_num) (gap_pos _)).ne'
  exact (contDiff_const.add ((contDiff_fst.comp contDiff_shear).div h0 h1)).prodMk
    ((contDiff_const.add ((contDiff_fst.comp (contDiff_snd.comp contDiff_shear)).div h0 h1)).prodMk
      (contDiff_altitude.comp contDiff_shear))

/-- The point `x` is not close to the points that have no place in the drawing. -/
def IsDrawn (x : ℝ × ℝ × ℝ) : Prop :=
  1 / 50 < normSq (shear x) ∧ 1 / 50 < length (shear x) + (shear x).2.2

theorem isOpen_isDrawn : IsOpen {x | IsDrawn x} := by
  have h := (contDiff_normSq.comp contDiff_shear).continuous
  exact (isOpen_lt continuous_const h).inter (isOpen_lt continuous_const
    (h.sqrt.add (continuous_snd.comp (continuous_snd.comp contDiff_shear.continuous))))

variable {x : ℝ × ℝ × ℝ}

theorem length_shear_pos (h : IsDrawn x) : 0 < length (shear x) :=
  Real.sqrt_pos.2 (lt_trans (by norm_num) h.1)

theorem altitude_shear (h : IsDrawn x) : altitude (shear x) = length (shear x) := by
  rw [altitude, stay_of_le h.1.le]
  rfl

theorem gap_shear (h : IsDrawn x) : gap (shear x) = length (shear x) + (shear x).2.2 := by
  rw [gap, altitude_shear h, stay_of_le h.2.le]

theorem draw_eq (h : IsDrawn x) :
    draw x = (1 / 2 + (shear x).1 / (6 * (length (shear x) + (shear x).2.2)),
      1 / 2 + (shear x).2.1 / (6 * (length (shear x) + (shear x).2.2)),
        length (shear x)) := by
  rw [draw, altitude_shear h, gap_shear h]

theorem undraw_draw (h : IsDrawn x) : undraw (draw x) = x := by
  have hr := length_shear_pos h
  have hs : length (shear x) ^ 2 = (shear x).1 ^ 2 + (shear x).2.1 ^ 2 + (shear x).2.2 ^ 2 :=
    length_sq _
  have hg : 0 < length (shear x) + (shear x).2.2 := by linarith [h.2]
  have key : (draw x).2.2 • dir ((draw x).1, (draw x).2.1) = shear x := by
    simp only [draw_eq h, dir, Prod.smul_mk, smul_eq_mul]
    set r := length (shear x)
    set g := r + (shear x).2.2
    have e : ∀ a : ℝ, 6 * (1 / 2 + a / (6 * g)) - 3 = a / g := fun a => by
      field_simp
      ring
    have hn : 1 + ((shear x).1 / g) ^ 2 + ((shear x).2.1 / g) ^ 2 = 2 * r / g := by
      field_simp
      linear_combination -hs
    have hm : 1 - ((shear x).1 / g) ^ 2 - ((shear x).2.1 / g) ^ 2 = 2 * (shear x).2.2 / g := by
      field_simp
      linear_combination hs
    simp only [e, hn, hm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp
  rw [undraw, key, unshear_shear]

theorem draw_height_pos (x : ℝ × ℝ × ℝ) : 0 < (draw x).2.2 := altitude_pos _

theorem injOn_draw : InjOn draw {x | IsDrawn x} := fun x hx y hy h => by
  rw [← undraw_draw hx, h, undraw_draw hy]

theorem draw_undraw {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) (h : IsDrawn (undraw p)) :
    draw (undraw p) = p :=
  injOn_undraw (draw_height_pos _) hp (undraw_draw h)

theorem fderiv_undraw_draw (h : IsDrawn x) (ξ : ℝ × ℝ × ℝ) :
    fderiv ℝ undraw (draw x) (fderiv ℝ draw x ξ) = ξ := by
  have h1 : fderiv ℝ (undraw ∘ draw) x = (fderiv ℝ undraw (draw x)).comp (fderiv ℝ draw x) :=
    fderiv_comp x (contDiff_undraw.differentiable (by simp) _)
      (contDiff_draw.differentiable (by simp) _)
  have h2 : undraw ∘ draw =ᶠ[𝓝 x] id :=
    (isOpen_isDrawn.eventually_mem h).mono fun y hy => undraw_draw hy
  rw [h2.fderiv_eq, fderiv_id] at h1
  exact (DFunLike.congr_fun h1 ξ).symm

theorem injective_fderiv_draw (h : IsDrawn x) : Function.Injective (fderiv ℝ draw x) :=
  fun a b hab => by rw [← fderiv_undraw_draw h a, hab, fderiv_undraw_draw h b]

/-- The drawing preserves orientation. -/
theorem det3_fderiv_draw_pos (h : IsDrawn x) {u v w : ℝ × ℝ × ℝ} (hv : 0 < det3 u v w) :
    0 < det3 (fderiv ℝ draw x u) (fderiv ℝ draw x v) (fderiv ℝ draw x w) := by
  have e := det3_map (fderiv ℝ undraw (draw x)) (fderiv ℝ draw x u) (fderiv ℝ draw x v)
    (fderiv ℝ draw x w)
  rw [fderiv_undraw_draw h, fderiv_undraw_draw h, fderiv_undraw_draw h] at e
  exact (mul_pos_iff_of_pos_left (det3_fderiv_undraw_pos (draw_height_pos x))).1 (e ▸ hv)

theorem fderiv_shear (x ξ : ℝ × ℝ × ℝ) : fderiv ℝ shear x ξ =
    toFrame ξ + (0, 0, deriv rise (toFrame x).1 * (toFrame ξ).1) := by
  have h := toFrame.hasFDerivAt.add ((hasFDerivAt_const (0 : ℝ) x).prodMk
    ((hasFDerivAt_const (0 : ℝ) x).prodMk ((contDiff_rise.differentiable (by simp)
      (toFrame x).1).hasDerivAt.comp_hasFDerivAt x
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp toFrame).hasFDerivAt)))
  exact DFunLike.congr_fun h.fderiv ξ

/-- The points near the middle are drawn. -/
theorem isDrawn_of_normSq_le (hx : normSq x ≤ 1 / 100) : IsDrawn x := by
  have h : (toFrame x).1 ^ 2 + (toFrame x).2.1 ^ 2 + (toFrame x).2.2 ^ 2 ≤ 1 / 100 :=
    (normSq_toFrame x).trans_le hx
  have h1 : |(toFrame x).1| ≤ 3 / 20 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have h2 : -(1 / 10) ≤ (toFrame x).2.2 := by nlinarith
  have e : (shear x).2.2 = (toFrame x).2.2 + 1 / 4 := by rw [shear, rise_of_abs_le h1]; rfl
  have h3 : 1 / 50 < normSq (shear x) := by
    rw [normSq, e]
    nlinarith [sq_nonneg (shear x).1, sq_nonneg (shear x).2.1]
  refine ⟨h3, ?_⟩
  rw [e]
  linarith [show 0 ≤ length (shear x) from Real.sqrt_nonneg _]

/-- The points of a cone around the plane of the first two vectors of the frame are drawn. -/
theorem isDrawn_of_sq_le
    (hx : 5 * (toFrame x).2.2 ^ 2 ≤ 4 * ((toFrame x).1 ^ 2 + (toFrame x).2.1 ^ 2)) :
    IsDrawn x := by
  have e : shear x = ((toFrame x).1, (toFrame x).2.1, (toFrame x).2.2 + rise (toFrame x).1) :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)
  rw [IsDrawn, normSq, e]
  dsimp only
  generalize toFrame x = y at hx
  have h0 := rise_nonneg y.1
  have key : 1 / 50 < y.1 ^ 2 + y.2.1 ^ 2 + (y.2.2 + rise y.1) ^ 2 ∧
      0 < y.1 ^ 2 + y.2.1 ^ 2 + (y.2.2 + rise y.1) / 25 - 1 / 2500 := by
    rcases le_or_gt |y.1| (3 / 20) with h | h
    · rw [rise_of_abs_le h]
      constructor <;> nlinarith [sq_nonneg (y.2.2 + 1 / 9), sq_nonneg (y.2.2 + 2 / 125)]
    · have h1 : 9 / 400 < y.1 ^ 2 := by
        rw [← sq_abs]
        nlinarith
      constructor <;> nlinarith [sq_nonneg (y.2.2 + 4 / 125), sq_nonneg y.2.1,
        sq_nonneg (y.2.2 + rise y.1)]
  refine ⟨key.1, ?_⟩
  rw [← sub_lt_iff_lt_add]
  refine Real.lt_sqrt_of_sq_lt ?_
  linarith [key.2]

/-- The derivative of the height of the drawing. -/
theorem fderiv_draw_height (h : IsDrawn x) (ξ : ℝ × ℝ × ℝ) :
    (fderiv ℝ draw x ξ).2.2 = ((shear x).1 * (fderiv ℝ shear x ξ).1 +
      (shear x).2.1 * (fderiv ℝ shear x ξ).2.1 + (shear x).2.2 * (fderiv ℝ shear x ξ).2.2) /
        length (shear x) := by
  have hs := (contDiff_shear.differentiable (by simp) x).hasFDerivAt
  have h1 : HasFDerivAt (fun y => length (shear y)) _ x :=
    (((hs.fst.pow 2).add (hs.snd.fst.pow 2)).add (hs.snd.snd.pow 2)).sqrt
      (lt_trans (by norm_num) h.1).ne'
  have h2 : (fun y => (draw y).2.2) =ᶠ[𝓝 x] fun y => length (shear y) :=
    (isOpen_isDrawn.eventually_mem h).mono fun y hy => altitude_shear hy
  refine (DFunLike.congr_fun (((contDiff_draw.differentiable (by simp)
    x).hasFDerivAt.snd.snd.fderiv.symm.trans h2.fderiv_eq).trans h1.fderiv) ξ).trans ?_
  simp [length]
  ring

/-- Near the middle the height grows along `ξ` when this number is positive. -/
theorem fderiv_draw_height_pos (hx : normSq x ≤ 1 / 100) {ξ : ℝ × ℝ × ℝ}
    (hξ : 0 < 12 * (x.1 * ξ.1 + x.2.1 * ξ.2.1 + x.2.2 * ξ.2.2) - ξ.1 + 2 * ξ.2.1 - 2 * ξ.2.2) :
    0 < (fderiv ℝ draw x ξ).2.2 := by
  have h := isDrawn_of_normSq_le hx
  have h1 : |(toFrame x).1| < 3 / 20 := by
    have : (toFrame x).1 ^ 2 + (toFrame x).2.1 ^ 2 + (toFrame x).2.2 ^ 2 ≤ 1 / 100 :=
      (normSq_toFrame x).trans_le hx
    exact abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  rw [fderiv_draw_height h]
  refine div_pos ?_ (length_shear_pos h)
  rw [fderiv_shear, deriv_rise_of_abs_lt h1, shear, rise_of_abs_le h1.le]
  simp only [toFrame_apply, Prod.fst_add, Prod.snd_add]
  linarith

/-! ### The embedding -/

/-- The points of space above the bottom of the cube at which the points of the open unit ball are
drawn. -/
def nhd : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2 ∧ normSq (undraw p) < 1}

theorem isOpen_nhd : IsOpen nhd :=
  (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    (isOpen_lt (contDiff_normSq.comp contDiff_undraw).continuous continuous_const)

theorem draw_mem_nhd (h : IsDrawn x) (hx : normSq x < 1) : draw x ∈ nhd :=
  ⟨draw_height_pos x, by rwa [undraw_draw h]⟩

variable (B : UnitBall.Model)

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ {p : ℝ × ℝ × ℝ} (hp : normSq p ≤ 1) : B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨y, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The point of the ball that is drawn at `p`. -/
def chart (p : ℝ × ℝ × ℝ) : B.W.carrier := B.σ (undraw p)

theorem chart_draw (h : IsDrawn x) : chart B (draw x) = B.σ x := by
  rw [chart, undraw_draw h]

theorem contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (chart B) nhd :=
  B.contMDiffOn_σ.comp contDiff_undraw.contMDiff.contMDiffOn fun _ hp => hp.2

theorem injOn_chart : InjOn (chart B) nhd := fun p hp q hq h => by
  have h' := congrArg B.ι h
  rw [chart, chart, ι_σ B hp.2.le, ι_σ B hq.2.le] at h'
  exact injOn_undraw hp.1 hq.1 h'

theorem preservesAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation (chart B) p :=
  (B.preservesAt_σ _ hp.2).comp (preservesAt_space_of_det3_pos (det3_fderiv_undraw_pos hp.1))
    ((B.contMDiffOn_σ.contMDiffAt (isOpen_openBall.mem_nhds hp.2)).mdifferentiableAt
      (by simp)) (contDiff_undraw.differentiable (by simp) p).mdifferentiableAt

/-! ### The boundary sphere -/

/-- The point of the sphere that is drawn over the point `q` of the square, on the top face. -/
def rim (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.SphereCone.radial rightPole (ofCoords3 (ofFrame (dir q)))

theorem norm_ofCoords3 (x : ℝ × ℝ × ℝ) : ‖ofCoords3 x‖ ^ 2 = normSq x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ofCoords3_apply]
  simp [normSq]

theorem coe_rim (q : ℝ × ℝ) :
    ((rim q).1 : EuclideanSpace ℝ (Fin 3)) = ofCoords3 (ofFrame (dir q)) := by
  have h : ‖ofCoords3 (ofFrame (dir q))‖ = 1 := by
    have := norm_ofCoords3 (ofFrame (dir q))
    rw [normSq_ofFrame, normSq_dir] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hne : ofCoords3 (ofFrame (dir q)) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have h1 := Manifold.SphereCone.coe_radial rightPole hne
  rw [h, inv_one, one_smul] at h1
  exact h1

theorem mdifferentiableAt_rim (q : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) rim q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hne : ofCoords3 (ofFrame (dir q)) ≠ 0 := fun h0 => by
    have := norm_ofCoords3 (ofFrame (dir q))
    rw [normSq_ofFrame, normSq_dir, h0, norm_zero] at this
    norm_num at this
  have hr : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡 2) ∞
      (Manifold.SphereCone.radial (E := EuclideanSpace ℝ (Fin (2 + 1))) rightPole)
      (ofCoords3 (ofFrame (dir q))) :=
    (Manifold.SphereCone.contMDiffOn_radial _).contMDiffAt (isOpen_ne.mem_nhds hne)
  have hv : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (fun q => ofCoords3 (ofFrame (dir q))) q :=
    ((ofCoords3.contDiff.comp (ofFrame.contDiff.comp contDiff_dir)).contDiffAt).contMDiffAt
  exact (hr.comp q hv).mdifferentiableAt (by simp)

/-- The image in space of the differential of `FurtherTheory.DualBall.rim`. -/
theorem spaceVector_mfderiv_rim (q v : ℝ × ℝ) :
    spaceVector (rim q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) rim q v) =
      ofCoords3 (ofFrame (fderiv ℝ dir q v)) := by
  rw [UnitBall.Model.spaceVector_mfderiv (mdifferentiableAt_rim q), funext coe_rim]
  have h := (ofCoords3.comp ofFrame).hasFDerivAt.comp q
    (contDiff_dir.differentiable (by simp) q).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv v

/-- The point `x` of the unit sphere is away from the shear and drawn at an inner point of the top
face. -/
def IsOnTop (x : ℝ × ℝ × ℝ) : Prop :=
  2 / 7 < |(toFrame x).1| ∧ |(toFrame x).1| < 3 * (1 + (toFrame x).2.2) ∧
    |(toFrame x).2.1| < 3 * (1 + (toFrame x).2.2)

/-- Near the top face the drawing is radial. -/
theorem draw_smul (h : IsOnTop x) (hx : normSq x = 1) {t : ℝ} (ht : 1 / 4 ≤ t * |(toFrame x).1|) :
    IsDrawn (t • x) ∧ draw (t • x) = (1 / 2 + (toFrame x).1 / (6 * (1 + (toFrame x).2.2)),
      1 / 2 + (toFrame x).2.1 / (6 * (1 + (toFrame x).2.2)), t) := by
  obtain ⟨h1, h2, -⟩ := h
  have hc : (toFrame x).1 ^ 2 + (toFrame x).2.1 ^ 2 + (toFrame x).2.2 ^ 2 = 1 :=
    (normSq_toFrame x).trans hx
  have h3 : |(toFrame x).1| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith [sq_nonneg (toFrame x).2.1, sq_nonneg (toFrame x).2.2]
  have h4 : 1 / 4 ≤ t := by nlinarith
  have h5 : 1 / 50 < t * (1 + (toFrame x).2.2) := by nlinarith
  have e1 : shear (t • x) = t • toFrame x := by
    rw [shear_of_le_abs, map_smul]
    rwa [map_smul, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
  have e2 : normSq (shear (t • x)) = t ^ 2 := by
    rw [e1, normSq_smul, normSq_toFrame, hx, mul_one]
  have e3 : length (shear (t • x)) = t := (congrArg Real.sqrt e2).trans (Real.sqrt_sq (by linarith))
  have hd : IsDrawn (t • x) := by
    refine ⟨by rw [e2]; nlinarith, ?_⟩
    rw [e3, e1, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
    linarith
  refine ⟨hd, ?_⟩
  have h6 : 0 < 1 + (toFrame x).2.2 := by linarith
  rw [draw_eq hd, e3, e1]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp

theorem draw_of_isOnTop (h : IsOnTop x) (hx : normSq x = 1) :
    IsDrawn x ∧ draw x = (1 / 2 + (toFrame x).1 / (6 * (1 + (toFrame x).2.2)),
      1 / 2 + (toFrame x).2.1 / (6 * (1 + (toFrame x).2.2)), 1) := by
  have := draw_smul h hx (t := 1) (by linarith [h.1])
  rwa [one_smul] at this

/-- The coordinates of a point of the sphere. -/
theorem normSq_coords3 (y : (ClosedOrientedManifold.sphere 2).carrier) :
    normSq (coords3 y.1) = 1 := by
  have h : ‖(y.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere y
  rw [← norm_ofCoords3, ofCoords3_coords3, h, one_pow]

variable {C : Type*}

/-- The point of the top face of the cube at which the marked point `p` of the sphere is drawn, with
its framing. -/
def endPoint (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  let v := fderiv ℝ draw (coords3 p.pt.1) (coords3 (spaceVector p.pt p.vec))
  (((draw (coords3 p.pt.1)).1, (draw (coords3 p.pt.1)).2.1), (v.1, v.2.1), p.colour, p.positive)

/-- The point of the top face for a marked point on a curve in the sphere, framed by the velocity of
the curve. -/
theorem endPoint_mk {γ : ℝ → (ClosedOrientedManifold.sphere 2).carrier}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0) (ε : Bool)
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 1 ≠ 0) (c : C) :
    endPoint ⟨γ 0, ε, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 1, h, c⟩ =
      (((draw (coords3 (γ 0).1)).1, (draw (coords3 (γ 0).1)).2.1),
        deriv (fun t => ((draw (coords3 (γ t).1)).1, (draw (coords3 (γ t).1)).2.1)) 0, c, ε) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : DifferentiableAt ℝ (fun t => ((γ t).1 : EuclideanSpace ℝ (Fin 3))) 0 :=
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt (by simp)).comp 0 hγ)
  have h2 := (contDiff_draw.differentiable (by simp)
    (coords3 (γ 0).1)).hasFDerivAt.comp_hasDerivAt 0
      (coords3.hasFDerivAt.comp_hasDerivAt 0 h1.hasDerivAt)
  have h3 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt 0 h2
  refine Prod.ext rfl (Prod.ext (Eq.trans ?_ h3.deriv.symm) rfl)
  exact congrArg (fun v => ((fderiv ℝ draw (coords3 (γ 0).1) (coords3 v)).1,
    (fderiv ℝ draw (coords3 (γ 0).1) (coords3 v)).2.1)) (UnitBall.Model.spaceVector_mfderiv hγ 1)

variable {p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)}

theorem dir_endPoint (h : IsOnTop (coords3 p.pt.1)) :
    dir (endPoint p).1 = toFrame (coords3 p.pt.1) := by
  obtain ⟨hd, he⟩ := draw_of_isOnTop h (normSq_coords3 p.pt)
  have e := congrArg shear (undraw_draw hd)
  rw [undraw, shear_unshear, congrArg (fun x => x.2.2) he, one_smul,
    shear_of_le_abs (by linarith [h.1])] at e
  exact e

theorem rim_endPoint (h : IsOnTop (coords3 p.pt.1)) : rim (endPoint p).1 = p.pt := by
  apply Subtype.ext
  rw [coe_rim, dir_endPoint h, ofFrame_toFrame, ofCoords3_coords3]

theorem mfderiv_rim_endPoint (h : IsOnTop (coords3 p.pt.1)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) rim (endPoint p).1 (endPoint p).2.1 = p.vec := by
  obtain ⟨hd, he⟩ := draw_of_isOnTop h (normSq_coords3 p.pt)
  have h4 : 1 / 4 < |(toFrame (coords3 p.pt.1)).1| := by linarith [h.1]
  have key := spaceVector_mfderiv_rim (endPoint p).1 (endPoint p).2.1
  rw [rim_endPoint h] at key
  refine spaceVector_injective p.pt (key.trans ?_)
  set x := coords3 p.pt.1 with hx
  set w := coords3 (spaceVector p.pt p.vec) with hw
  have hxw : x.1 * w.1 + x.2.1 * w.2.1 + x.2.2 * w.2.2 = 0 := by
    have := inner_spaceVector p.pt p.vec
    rw [PiLp.inner_apply, Fin.sum_univ_three] at this
    simp only [hx, hw, coords3_apply]
    simpa [mul_comm] using this
  have h2 : (fderiv ℝ draw x w).2.2 = 0 := by
    rw [fderiv_draw_height hd, shear_of_le_abs h4.le, fderiv_shear, deriv_rise_of_lt_abs h4,
      div_eq_zero_iff]
    left
    refine Eq.trans ?_ hxw
    simp only [toFrame_apply, Prod.fst_add, Prod.snd_add]
    ring
  have e := fderiv_undraw_draw hd w
  have h3 : dir ((draw x).1, (draw x).2.1) = toFrame x := dir_endPoint h
  rw [fderiv_undraw, fderiv_unshear, h2, congrArg (fun x => x.2.2) he, h3, zero_smul, add_zero,
    one_smul, one_smul, deriv_rise_of_lt_abs h4, zero_mul] at e
  rw [← ofCoords3_coords3 (spaceVector p.pt p.vec), ← hw, ← e]
  exact congrArg (fun v => ofCoords3 (ofFrame v)) (sub_zero _).symm

theorem isProductEnd_endPoint (h : IsOnTop (coords3 p.pt.1)) :
    DGGPR.IsProductEnd B.W.outCollar nhd (chart B) true (endPoint p) p := by
  have hc : Continuous fun q : ℝ × ℝ => |(dir q).1| :=
    continuous_abs.comp (continuous_fst.comp contDiff_dir.continuous)
  refine ⟨rfl, rfl, rim, fun u => 1 - u, {q | 2 / 7 < |(dir q).1|}, 1 / 8,
    isOpen_lt continuous_const hc, ?_, by norm_num, Continuous.continuousOn (by fun_prop), ?_, ?_,
    rim_endPoint h, mfderiv_rim_endPoint h, ?_⟩
  · rw [Set.mem_ofPred_eq, dir_endPoint h]
    exact h.1
  · rintro u ⟨h0, h1⟩
    constructor <;> linarith
  · have hk : ContinuousAt (fun u : ℝ => 1 - u) 0 := by fun_prop
    have h1 := hk.tendsto
    rw [sub_zero] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  · rintro q (hq : 2 / 7 < |(dir q).1|) u ⟨h0, h1⟩
    have e : undraw (q.1, q.2, 1 - u) = (1 - u) • ofFrame (dir q) := by
      rw [undraw, unshear_of_le_abs, map_smul]
      rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    refine ⟨⟨by show 0 < 1 - u; linarith, ?_⟩, ?_⟩
    · rw [e, normSq_smul, normSq_ofFrame, normSq_dir]
      nlinarith
    · have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg h0.le
      have hι := B.ι_outCollar (Manifold.halfLineMk u) (by rw [hcoord]; exact h1) (rim q)
      rw [chart, e, ← B.σ_ι (B.W.outCollar (Manifold.halfLineMk u, rim q)), hι, hcoord, coe_rim,
        ofCoords3_apply]
      rfl

/-- The points of the top face of the cube at which given marked points of the sphere are drawn. -/
def top (P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2))) (hP : P.Finite)
    (hi : InjOn DGGPR.MarkedPoint.pt P) (h : ∀ p ∈ P, IsOnTop (coords3 p.pt.1)) : Boundary C where
  pts := endPoint '' P
  finite := hP.image _
  mem_openSquare := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h2, h3⟩ := h p hp
    have e := (draw_of_isOnTop (h p hp) (normSq_coords3 p.pt)).2
    have h4 : 0 < 1 + (toFrame (coords3 p.pt.1)).2.2 := by
      linarith [abs_nonneg (toFrame (coords3 p.pt.1)).1]
    have key : ∀ a : ℝ, |a| < 3 * (1 + (toFrame (coords3 p.pt.1)).2.2) →
        1 / 2 + a / (6 * (1 + (toFrame (coords3 p.pt.1)).2.2)) ∈ Ioo (0 : ℝ) 1 := fun a ha => by
      have := abs_lt.1 ha
      constructor
      · rw [← neg_lt_iff_pos_add', lt_div_iff₀ (by positivity)]
        linarith
      · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
        linarith
    rw [endPoint, e]
    exact ⟨key _ h2, key _ h3⟩
  framing_ne_zero := by
    rintro _ ⟨p, hp, rfl⟩ h0
    have e := mfderiv_rim_endPoint (h p hp)
    rw [h0] at e
    exact p.vec_ne_zero (e.symm.trans (map_zero _))
  position_injective := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    have := congrArg rim e
    rw [rim_endPoint (h p hp), rim_endPoint (h q hq)] at this
    rw [hi hp hq this]

end FurtherTheory.DualBall
