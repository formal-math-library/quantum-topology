/-
Toroidal coordinates of three-space around a circle.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Toroidal coordinates

In `ℂ × ℝ` let `K` be the circle `|u| = 1/4`, `h = 0`.  The number `bipolar (u, h)` has the angle
`β` under which the circle is seen, and with `v = vec (u, h)` one has
`(u, h) = point (v, β) = (C - cos β)⁻¹ • (v, sin β) / 4` for `C = √(1 + |v|²)`.

* `HandleCalculus.Stabilising.toroidalDiffeo m`: these coordinates, with `β` in
  `(m - π, m + π)`, as a partial diffeomorphism.
-/

open Set Complex
open scoped Real ContDiff Manifold

noncomputable section

namespace HandleCalculus.Stabilising

/-- The radius of the circle. -/
def core : ℝ := 1 / 4

theorem core_pos : 0 < core := by norm_num [core]

theorem core_ne_zero : core ≠ 0 := core_pos.ne'

/-- The square of the norm of a point of three-space. -/
def heightSq (x : ℂ × ℝ) : ℝ := ‖x.1‖ ^ 2 + x.2 ^ 2

/-- A complex number that vanishes on the circle and has the angle under which it is seen. -/
def bipolar (x : ℂ × ℝ) : ℂ := ⟨heightSq x - core ^ 2, 2 * core * x.2⟩

/-- The toroidal coordinate transverse to the angle. -/
def vec (x : ℂ × ℝ) : ℂ := (2 * core / ‖bipolar x‖) • x.1

/-- The hyperbolic cosine of the toroidal radius. -/
def radius (v : ℂ) : ℝ := √(1 + ‖v‖ ^ 2)

/-- The point with given toroidal coordinates. -/
def point (q : ℂ × ℝ) : ℂ × ℝ :=
  (core / (radius q.1 - Real.cos q.2)) • (q.1, Real.sin q.2)

theorem radius_sq (v : ℂ) : radius v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_radius (v : ℂ) : 1 ≤ radius v :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖v‖])

/-- The pairs that are toroidal coordinates of a finite point. -/
def pointDomain (q : ℂ × ℝ) : Prop := 0 < radius q.1 - Real.cos q.2

theorem bipolar_point {q : ℂ × ℝ} (hq : pointDomain q) :
    bipolar (point q) = (2 * core ^ 2 / (radius q.1 - Real.cos q.2)) • dirPoint q.2 := by
  have hd : radius q.1 - Real.cos q.2 ≠ 0 := ne_of_gt hq
  have hr := radius_sq q.1
  have hsc := Real.sin_sq_add_cos_sq q.2
  refine Complex.ext ?_ ?_
  · simp only [bipolar, heightSq, point, dirPoint, Complex.smul_re, Prod.smul_mk, norm_smul,
      smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    linear_combination core ^ 2 * hsc - core ^ 2 * hr
  · simp only [bipolar, point, dirPoint, Complex.smul_im, Prod.smul_mk, smul_eq_mul]
    field_simp

theorem norm_bipolar_point {q : ℂ × ℝ} (hq : pointDomain q) :
    ‖bipolar (point q)‖ = 2 * core ^ 2 / (radius q.1 - Real.cos q.2) := by
  rw [bipolar_point hq, norm_smul, norm_dirPoint, mul_one, Real.norm_of_nonneg]
  exact div_nonneg (by positivity) hq.le

theorem vec_point {q : ℂ × ℝ} (hq : pointDomain q) : vec (point q) = q.1 := by
  have hd : radius q.1 - Real.cos q.2 ≠ 0 := ne_of_gt hq
  rw [vec, norm_bipolar_point hq, point, Prod.smul_fst, smul_smul]
  convert one_smul ℝ q.1
  field_simp
  exact div_self core_ne_zero

theorem norm_bipolar_sq (x : ℂ × ℝ) :
    ‖bipolar x‖ ^ 2 = (heightSq x + core ^ 2) ^ 2 - 4 * core ^ 2 * ‖x.1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [bipolar, heightSq]
  ring

theorem radius_vec {x : ℂ × ℝ} (hx : bipolar x ≠ 0) :
    radius (vec x) = (heightSq x + core ^ 2) / ‖bipolar x‖ := by
  have hn : 0 < ‖bipolar x‖ := norm_pos_iff.2 hx
  rw [radius, Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (by unfold heightSq; positivity)
    hn.le), vec, norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity [core_pos]) hn.le)]
  field_simp
  linear_combination norm_bipolar_sq x

theorem cos_angle_eq (m : ℝ) {x : ℂ × ℝ} (hx : bipolar x ≠ 0) :
    Real.cos (angle m (bipolar x)) = (heightSq x - core ^ 2) / ‖bipolar x‖ ∧
      Real.sin (angle m (bipolar x)) = 2 * core * x.2 / ‖bipolar x‖ := by
  have hn : ‖bipolar x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h := norm_smul_dirPoint_angle m (bipolar x)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [dirPoint, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
  refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hn, mul_comm]
  · exact hre
  · exact him

theorem pointDomain_vec_angle (m : ℝ) {x : ℂ × ℝ} (hx : bipolar x ≠ 0) :
    radius (vec x) - Real.cos (angle m (bipolar x)) = 2 * core ^ 2 / ‖bipolar x‖ := by
  rw [radius_vec hx, (cos_angle_eq m hx).1, ← sub_div]
  ring

theorem point_vec_angle (m : ℝ) {x : ℂ × ℝ} (hx : bipolar x ≠ 0) :
    point (vec x, angle m (bipolar x)) = x := by
  have hn : ‖bipolar x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [point, pointDomain_vec_angle m hx, (cos_angle_eq m hx).2, vec, Prod.smul_mk, smul_smul]
  refine Prod.ext ?_ ?_
  · convert one_smul ℝ x.1
    field_simp
    exact div_self core_ne_zero
  · simp only [smul_eq_mul]
    field_simp
    exact mul_div_cancel_left₀ _ core_ne_zero

theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity

theorem contDiff_heightSq : ContDiff ℝ ∞ heightSq :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)

theorem contDiff_bipolar : ContDiff ℝ ∞ bipolar := by
  have e : bipolar = fun x => ofRealCLM (heightSq x - core ^ 2) +
      ofRealCLM (2 * core * x.2) * I := by
    funext x
    refine Complex.ext ?_ ?_ <;> simp [bipolar, sq]
  rw [e]
  exact (ofRealCLM.contDiff.comp (contDiff_heightSq.sub contDiff_const)).add
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)

theorem contDiffAt_vec {x : ℂ × ℝ} (hx : bipolar x ≠ 0) : ContDiffAt ℝ ∞ vec x :=
  (contDiffAt_const.div ((contDiffAt_norm ℝ hx).comp x contDiff_bipolar.contDiffAt)
    (norm_ne_zero_iff.2 hx)).smul contDiffAt_fst

theorem contDiffAt_point {q : ℂ × ℝ} (hq : pointDomain q) : ContDiffAt ℝ ∞ point q :=
  (contDiffAt_const.div ((contDiff_radius.comp contDiff_fst).contDiffAt.sub
    (contDiff_snd.cos).contDiffAt) (ne_of_gt hq)).smul
    (contDiffAt_fst.prodMk (contDiff_snd.sin).contDiffAt)

/-- The toroidal coordinates with the angle in `(m - π, m + π)`. -/
def toroidalDiffeo (m : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun x := (vec x, angle m (bipolar x))
  invFun := point
  source := bipolar ⁻¹' branchDomain m
  target := {q | pointDomain q ∧ q.2 ∈ Ioo (m - π) (m + π)}
  map_source' x hx := by
    refine ⟨?_, angle_mem_Ioo hx⟩
    rw [pointDomain, pointDomain_vec_angle m (ne_zero_of_mem_branchDomain hx)]
    exact div_pos (by positivity [core_pos]) (norm_pos_iff.2 (ne_zero_of_mem_branchDomain hx))
  map_target' q hq := by
    rw [mem_preimage, bipolar_point hq.1]
    exact smul_dirPoint_mem_branchDomain (div_pos (by positivity [core_pos]) hq.1) hq.2
  left_inv' x hx := point_vec_angle m (ne_zero_of_mem_branchDomain hx)
  right_inv' q hq := by
    refine Prod.ext (vec_point hq.1) ?_
    rw [bipolar_point hq.1]
    exact angle_smul_dirPoint (div_pos (by positivity [core_pos]) hq.1) (Ioo_subset_Ioc_self hq.2)
  open_source := (isOpen_branchDomain m).preimage contDiff_bipolar.continuous
  open_target := (isOpen_lt continuous_const ((contDiff_radius.continuous.comp continuous_fst).sub
    (Real.continuous_cos.comp continuous_snd))).inter (isOpen_Ioo.preimage continuous_snd)
  contMDiffOn_toFun x hx :=
    ((contDiffAt_vec (ne_zero_of_mem_branchDomain hx)).prodMk
      ((contDiffAt_angle hx).comp x contDiff_bipolar.contDiffAt)).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun q hq := (contDiffAt_point hq.1).contMDiffAt.contMDiffWithinAt

end HandleCalculus.Stabilising

end
