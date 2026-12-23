/-
The hollow ball of one flat disc through the centre of the 4-ball, in coordinates: a chart onto
a quarter of `S¹ × S³`, and the tripling of angles onto the other three quarters.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# The hollow ball of one flat disc, in coordinates

Let `0 < ε < 1`.  The hollow ball `Kirby.hollowBall {0} ε` is the set of the points
`(z, w)` of `ℂ² = ℝ⁴` with `|z|² + |w|² ≤ 1` and `|w| ≥ ε`, a solid torus with corners along
the torus `|z|² + |w|² = 1`, `|w| = ε`.  The vector `v = (z, |w| - ε, 1 - |z|² - |w|²)` does not
vanish, and `(z, w) ↦ (w / |w|, v / ‖v‖)` is a local diffeomorphism of `{w ≠ 0}` into `S¹ × S³`
that maps the hollow ball onto the quarter `y₂ ≥ 0, y₃ ≥ 0`, corners onto corners.  For the
inverse put `a = y₀² + y₁² + y₂²` and `b = 2 ε y₂ + y₃`; the positive root `t` of
`a t² + b t = 1 - ε²` gives `z = t (y₀, y₁)` and `|w| = ε + t y₂`.

The map `ζ ↦ i ζ³ / |ζ|²` of the plane of `(y₂, y₃)` triples the angles: it maps the quarter
homeomorphically onto the other three quarters, fixing the norm.

## Main definitions

* `Kirby.DottedCircle.sphereFun ε`: the component `v / ‖v‖` of the chart.
* `Kirby.DottedCircle.ballFun ε`: the inverse `(u, y) ↦ (z, w)`.
* `Kirby.DottedCircle.turn`, `Kirby.DottedCircle.turnInv`: the tripling of angles and its inverse
  on the three quarters, as maps of `ℂ`; `Kirby.DottedCircle.inPlane` lets them act on the last
  two coordinates of `ℝ⁴`.

## Main results

* `Kirby.DottedCircle.ballFun_sphereFun`, `Kirby.DottedCircle.sphereFun_ballFun`: the chart and
  its inverse undo each other.
* `Kirby.DottedCircle.turnInv_turn`, `Kirby.DottedCircle.turn_turnInv`,
  `Kirby.DottedCircle.turn_mem_sector`, `Kirby.DottedCircle.turnInv_mem_quarter`: the tripling is
  a bijection of the quarter onto the three quarters.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Kirby.DottedCircle

open Manifold3.UnknotSurgery (phase)

variable {ε : ℝ}

/-- The square of the modulus of the second complex coordinate. -/
theorem norm_secondCoord_sq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖secondCoord p‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [secondCoord]
  ring

/-- The square of the norm of a point of `ℝ⁴` in terms of its first two coordinates and its
second complex coordinate. -/
theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + ‖secondCoord p‖ ^ 2 := by
  rw [norm_secondCoord_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The hollow ball of the disc of centre `0`: the points of the unit ball with `|w| ≥ ε`. -/
theorem mem_hollowBall_iff (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ hollowBall {0} ε ↔ ‖p‖ ≤ 1 ∧ ε ≤ ‖secondCoord p‖ := by
  simp [hollowBall]

/-- The boundary of the hollow ball of the disc of centre `0`: its points on the unit sphere
and its points with `|w| = ε`. -/
theorem mem_hollowSphere_iff (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ hollowSphere {0} ε ↔ p ∈ hollowBall {0} ε ∧ (‖p‖ = 1 ∨ ‖secondCoord p‖ = ε) := by
  simp [hollowSphere, and_or_left]

/-- The coordinates of `ℝ⁴` are smooth functions. -/
theorem contDiff_coord (i : Fin 4) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff

/-- The second complex coordinate is a smooth function. -/
theorem contDiff_secondCoord : ContDiff ℝ ∞ secondCoord :=
  Manifold3.UnknotSurgery.contDiff_wCoord

/-! ### The chart -/

/-- The vector `(z, |w| - ε, 1 - |z|² - |w|²)`. -/
def coordVec (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, ‖secondCoord p‖ - ε, 1 - ‖p‖ ^ 2]

/-- The sphere component `v / ‖v‖` of the chart. -/
def sphereFun (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ‖coordVec ε p‖⁻¹ • coordVec ε p

/-- The denominator `b + √(b² + 4 a (1 - ε²))` of the root of `a t² + b t = 1 - ε²`, for
`a = y₀² + y₁² + y₂²` and `b = 2 ε y₂ + y₃`. -/
def rootDenom (ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  2 * ε * y 2 + y 3 +
    √((2 * ε * y 2 + y 3) ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * (1 - ε ^ 2))

/-- The positive root of `a t² + b t = 1 - ε²`. -/
def root (ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ := 2 * (1 - ε ^ 2) / rootDenom ε y

/-- The inverse `(u, y) ↦ (t y₀, t y₁, (ε + t y₂) u)` of the chart. -/
def ballFun (ε : ℝ) (q : ℂ × EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[root ε q.2 * q.2 0, root ε q.2 * q.2 1, (ε + root ε q.2 * q.2 2) * q.1.re,
    (ε + root ε q.2 * q.2 2) * q.1.im]

/-- For `ε < 1` the vector of the chart does not vanish. -/
theorem coordVec_ne_zero (hε0 : 0 < ε) (hε : ε < 1) (p : EuclideanSpace ℝ (Fin 4)) :
    coordVec ε p ≠ 0 := by
  intro h
  have h' := fun i : Fin 4 => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have h0 : p 0 = 0 := by simpa [coordVec] using h' 0
  have h1 : p 1 = 0 := by simpa [coordVec] using h' 1
  have h2 : ‖secondCoord p‖ - ε = 0 := by simpa [coordVec] using h' 2
  have h3 : 1 - ‖p‖ ^ 2 = 0 := by simpa [coordVec] using h' 3
  rw [norm_sq_eq, h0, h1, show ‖secondCoord p‖ = ε by linarith] at h3
  nlinarith

/-- The sphere component of the chart lies on the unit sphere. -/
theorem norm_sphereFun (hε0 : 0 < ε) (hε : ε < 1) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖sphereFun ε p‖ = 1 := by
  rw [sphereFun, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (coordVec_ne_zero hε0 hε p))]

/-- A positive root of `a t² + b t = 1 - ε²` is the root, and the denominator is positive. -/
theorem root_eq (hε0 : 0 < ε) (hε : ε < 1) {y : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (ht : 0 < t)
    (h : (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * t ^ 2 + (2 * ε * y 2 + y 3) * t = 1 - ε ^ 2) :
    0 < rootDenom ε y ∧ root ε y = t := by
  set a := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 with ha
  set b := 2 * ε * y 2 + y 3 with hb
  have hc : 0 < 1 - ε ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := by positivity
  have h1 : 0 ≤ 2 * a * t + b := by
    by_contra hneg
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hneg) ht, mul_nonneg ha0 (sq_nonneg t)]
  have hs : √(b ^ 2 + 4 * a * (1 - ε ^ 2)) = 2 * a * t + b := by
    rw [← h, show b ^ 2 + 4 * a * (a * t ^ 2 + b * t) = (2 * a * t + b) ^ 2 by ring,
      Real.sqrt_sq h1]
  have hD : rootDenom ε y = 2 * (1 - ε ^ 2) / t := by
    rw [rootDenom, ← ha, ← hb, hs, ← h]
    field_simp
    ring
  refine ⟨hD ▸ by positivity, ?_⟩
  rw [root, hD]
  field_simp

/-- At a point with `y₂ ≥ 0`, `y₃ ≥ 0` of the unit sphere the denominator of the root is
positive. -/
theorem rootDenom_pos (hε0 : 0 < ε) (hε : ε < 1) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : ‖y‖ = 1) (h2 : 0 ≤ y 2) (h3 : 0 ≤ y 3) : 0 < rootDenom ε y := by
  have hc : 0 < 1 - ε ^ 2 := by nlinarith
  have hn : y 0 ^ 2 + y 1 ^ 2 + (y 2 ^ 2 + y 3 ^ 2) = 1 := by
    rw [← norm_secondCoord_sq, ← norm_sq_eq, hy, one_pow]
  have hb : 0 ≤ 2 * ε * y 2 + y 3 := by positivity
  rw [rootDenom]
  rcases h3.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  · refine add_pos_of_nonneg_of_pos hb (Real.sqrt_pos.2 ?_)
    have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by rw [← h] at hn; linarith
    rw [this]
    positivity

/-- The root solves its equation where the denominator is positive. -/
theorem root_spec (hε0 : 0 < ε) (hε : ε < 1) {y : EuclideanSpace ℝ (Fin 4)}
    (hD : 0 < rootDenom ε y) :
    0 < root ε y ∧
      (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * root ε y ^ 2 + (2 * ε * y 2 + y 3) * root ε y =
        1 - ε ^ 2 := by
  have hc : 0 < 1 - ε ^ 2 := by nlinarith
  set a := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 with ha
  set b := 2 * ε * y 2 + y 3 with hb
  have ha0 : 0 ≤ a := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * a * (1 - ε ^ 2) by positivity)
  refine ⟨div_pos (by positivity) hD, ?_⟩
  have hD' : rootDenom ε y ^ 2 - 2 * b * rootDenom ε y = 4 * a * (1 - ε ^ 2) := by
    rw [rootDenom, ← ha, ← hb]
    linear_combination hs
  rw [root]
  field_simp
  linear_combination -hD'

/-- The inverse undoes the chart off the plane `w = 0`. -/
theorem ballFun_sphereFun (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hw : secondCoord p ≠ 0) : ballFun ε (phase (secondCoord p), sphereFun ε p) = p := by
  set L := ‖coordVec ε p‖
  have hL : 0 < L := norm_pos_iff.2 (coordVec_ne_zero hε0 hε p)
  have hc : ∀ i, sphereFun ε p i = L⁻¹ * coordVec ε p i := fun i => rfl
  have hc' : sphereFun ε p 0 = L⁻¹ * p 0 ∧ sphereFun ε p 1 = L⁻¹ * p 1 ∧
      sphereFun ε p 2 = L⁻¹ * (‖secondCoord p‖ - ε) ∧
      sphereFun ε p 3 = L⁻¹ * (1 - ‖p‖ ^ 2) := ⟨hc 0, hc 1, hc 2, hc 3⟩
  obtain ⟨e0, e1, e2, e3⟩ := hc'
  have ht : root ε (sphereFun ε p) = L := by
    refine (root_eq hε0 hε hL ?_).2
    rw [e0, e1, e2, e3, norm_sq_eq p]
    field_simp
    ring
  have hr : ε + L * sphereFun ε p 2 = ‖secondCoord p‖ := by
    rw [e2]
    field_simp
    ring
  have hn : ‖secondCoord p‖ ≠ 0 := norm_ne_zero_iff.2 hw
  ext i
  fin_cases i <;> simp only [ballFun, ht, hr]
  · simp [e0, hL.ne']
  · simp [e1, hL.ne']
  · simp [phase, Complex.div_ofReal_re]
    exact mul_div_cancel₀ _ hn
  · simp [phase, Complex.div_ofReal_im]
    exact mul_div_cancel₀ _ hn

/-- The denominator of the root is positive on the image of the chart. -/
theorem rootDenom_sphereFun_pos (hε0 : 0 < ε) (hε : ε < 1) (p : EuclideanSpace ℝ (Fin 4)) :
    0 < rootDenom ε (sphereFun ε p) := by
  have hL : 0 < ‖coordVec ε p‖ := norm_pos_iff.2 (coordVec_ne_zero hε0 hε p)
  refine (root_eq hε0 hε (t := ‖coordVec ε p‖) hL ?_).1
  rw [show sphereFun ε p 0 = ‖coordVec ε p‖⁻¹ * p 0 from rfl,
    show sphereFun ε p 1 = ‖coordVec ε p‖⁻¹ * p 1 from rfl,
    show sphereFun ε p 2 = ‖coordVec ε p‖⁻¹ * (‖secondCoord p‖ - ε) from rfl,
    show sphereFun ε p 3 = ‖coordVec ε p‖⁻¹ * (1 - ‖p‖ ^ 2) from rfl, norm_sq_eq p]
  field_simp
  ring

/-- On the quarter `y₂ ≥ 0`, `y₃ ≥ 0` of `S¹ × S³` the inverse takes its values in the hollow
ball and the chart undoes it. -/
theorem sphereFun_ballFun (hε0 : 0 < ε) (hε : ε < 1) {u : ℂ} (hu : ‖u‖ = 1)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h2 : 0 ≤ y 2) (h3 : 0 ≤ y 3) :
    ballFun ε (u, y) ∈ hollowBall {0} ε ∧ sphereFun ε (ballFun ε (u, y)) = y ∧
      phase (secondCoord (ballFun ε (u, y))) = u := by
  obtain ⟨ht, hroot⟩ := root_spec hε0 hε (rootDenom_pos hε0 hε hy h2 h3)
  set t := root ε y with ht_def
  set p := ballFun ε (u, y) with hp
  have hr : 0 < ε + t * y 2 := by positivity
  have hw : secondCoord p = ((ε + t * y 2 : ℝ) : ℂ) * u := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      rfl
    · rw [Complex.im_ofReal_mul]
      rfl
  have hwn : ‖secondCoord p‖ = ε + t * y 2 := by
    rw [hw, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hv : coordVec ε p = t • y := by
    have h4 : 1 - ‖p‖ ^ 2 = t * y 3 := by
      rw [norm_sq_eq, hwn, show p 0 = t * y 0 from rfl, show p 1 = t * y 1 from rfl]
      linear_combination -hroot
    ext i
    fin_cases i <;> simp [coordVec, hwn, h4]
    · rfl
    · rfl
  refine ⟨(mem_hollowBall_iff p).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · have h4 : 1 - ‖p‖ ^ 2 = t * y 3 := by
      simpa [coordVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hv
    exact (sq_le_one_iff₀ (norm_nonneg p)).1 (by nlinarith [mul_nonneg ht.le h3])
  · rw [hwn]
    exact le_add_of_nonneg_right (mul_nonneg ht.le h2)
  · rw [sphereFun, hv, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos ht, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  · rw [phase, hwn, hw, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

/-- The hollow ball goes into the quarter `y₂ ≥ 0`, `y₃ ≥ 0`; its boundary is what goes to the
part `y₂ = 0` or `y₃ = 0`. -/
theorem sphereFun_mem_quarter (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ hollowBall {0} ε) :
    0 ≤ sphereFun ε p 2 ∧ 0 ≤ sphereFun ε p 3 ∧
      (sphereFun ε p 2 = 0 ∨ sphereFun ε p 3 = 0 ↔ p ∈ hollowSphere {0} ε) := by
  obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 hp
  have hL : 0 < ‖coordVec ε p‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (coordVec_ne_zero hε0 hε p))
  have e2 : sphereFun ε p 2 = ‖coordVec ε p‖⁻¹ * (‖secondCoord p‖ - ε) := rfl
  have e3 : sphereFun ε p 3 = ‖coordVec ε p‖⁻¹ * (1 - ‖p‖ ^ 2) := rfl
  refine ⟨e2 ▸ mul_nonneg hL.le (by linarith), e3 ▸ mul_nonneg hL.le ?_, ?_⟩
  · nlinarith [norm_nonneg p]
  · rw [mem_hollowSphere_iff, e2, e3, mul_eq_zero, mul_eq_zero, or_iff_right hL.ne',
      or_iff_right hL.ne', sub_eq_zero, sub_eq_zero]
    refine ⟨fun h => ⟨hp, ?_⟩, fun h => ?_⟩
    · exact h.symm.imp (fun h => (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1 h.symm)
        id
    · exact h.2.symm.imp id fun h => by rw [h, one_pow]

/-- The chart is smooth off the plane `w = 0`. -/
theorem contDiffAt_sphereFun (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hw : secondCoord p ≠ 0) : ContDiffAt ℝ ∞ (sphereFun ε) p := by
  have hv : ContDiffAt ℝ ∞ (coordVec ε) p := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_coord 0).contDiffAt
    · exact (contDiff_coord 1).contDiffAt
    · exact (((contDiffAt_norm ℝ hw).comp p contDiff_secondCoord.contDiffAt).sub contDiffAt_const)
    · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt
  exact (((contDiffAt_norm ℝ (coordVec_ne_zero hε0 hε p)).comp p hv).inv
    (norm_ne_zero_iff.2 (coordVec_ne_zero hε0 hε p))).smul hv

/-- The inverse is smooth where the denominator of the root is positive. -/
theorem contDiffAt_ballFun (hε0 : 0 < ε) (hε : ε < 1) {q : ℂ × EuclideanSpace ℝ (Fin 4)}
    (hq : 0 < rootDenom ε q.2) : ContDiffAt ℝ ∞ (ballFun ε) q := by
  have hy : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.2 i := fun i =>
    (contDiff_coord i).comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => 2 * ε * q.2 2 + q.2 3 :=
    (contDiff_const.mul (hy 2)).add (hy 3)
  have hdisc : 0 < (2 * ε * q.2 2 + q.2 3) ^ 2 +
      4 * (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) * (1 - ε ^ 2) := by
    have hc : 0 < 1 - ε ^ 2 := by nlinarith
    by_contra hle
    rw [rootDenom, Real.sqrt_eq_zero'.2 (not_lt.1 hle), add_zero] at hq
    exact hle (by positivity)
  have hD : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 4) => rootDenom ε q.2) q :=
    hb.contDiffAt.add (((hb.pow 2).add ((contDiff_const.mul
      ((((hy 0).pow 2).add ((hy 1).pow 2)).add ((hy 2).pow 2))).mul
        contDiff_const)).contDiffAt.sqrt hdisc.ne')
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 4) => root ε q.2) q :=
    contDiffAt_const.div hD hq.ne'
  have hr := (contDiffAt_const (c := ε)).add (ht.mul (hy 2).contDiffAt)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ht.mul (hy 0).contDiffAt
  · exact ht.mul (hy 1).contDiffAt
  · exact hr.mul (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  · exact hr.mul (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt

/-! ### Tripling the angles -/

/-- The tripling of angles `ζ ↦ i ζ³ / |ζ|²`, with `0 ↦ 0`. -/
def turn (ζ : ℂ) : ℂ := Complex.I * ζ ^ 3 / ((‖ζ‖ ^ 2 : ℝ) : ℂ)

/-- The inverse of the tripling on the three quarters: a third of the angle that is measured
from the bisector of the three quarters, turned back by an eighth of a turn. -/
def turnInv (ζ : ℂ) : ℂ :=
  (‖ζ‖ : ℂ) * Complex.exp
    (((ζ * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I)).arg / 3 + Real.pi / 4 : ℝ) *
      Complex.I)

/-- The tripling keeps the modulus. -/
theorem norm_turn (ζ : ℂ) : ‖turn ζ‖ = ‖ζ‖ := by
  rw [turn, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne ‖ζ‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The inverse of the tripling keeps the modulus. -/
theorem norm_turnInv (ζ : ℂ) : ‖turnInv ζ‖ = ‖ζ‖ := by
  rw [turnInv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

/-- The tripling in polar coordinates. -/
theorem turn_polar (r θ : ℝ) :
    turn ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      (r : ℂ) * Complex.exp ((3 * θ + Real.pi / 2 : ℝ) * Complex.I) := by
  have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have he : Complex.exp ((3 * θ + Real.pi / 2 : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) ^ 3 * Complex.I := by
    rw [show ((3 * θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((3 : ℕ) : ℂ) * (θ * Complex.I) + Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [turn, hn, he]
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · push_cast
    field_simp

/-- The turn by `2π` is the identity. -/
theorem exp_add_two_pi (θ : ℝ) :
    Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

/-- A point of the quarter is `|ζ| e ^ (i θ)` with `0 ≤ θ ≤ π/2`. -/
theorem arg_mem_of_quarter {ζ : ℂ} (h1 : 0 ≤ ζ.re) (h2 : 0 ≤ ζ.im) :
    ζ.arg ∈ Icc 0 (Real.pi / 2) :=
  ⟨Complex.arg_nonneg_iff.2 h2, Complex.arg_le_pi_div_two_iff.2 (Or.inl h1)⟩

/-- On the quarter the inverse undoes the tripling. -/
theorem turnInv_turn {ζ : ℂ} (h1 : 0 ≤ ζ.re) (h2 : 0 ≤ ζ.im) : turnInv (turn ζ) = ζ := by
  obtain ⟨ha, hb⟩ := arg_mem_of_quarter h1 h2
  rcases eq_or_ne ζ 0 with rfl | h0
  · simp [turn, turnInv]
  rw [turnInv, norm_turn]
  have key : turn ζ * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) =
      (‖ζ‖ : ℂ) * Complex.exp ((3 * ζ.arg - 3 * Real.pi / 4 : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, turn_polar, mul_assoc, ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add]
    rw [show 3 * ζ.arg + Real.pi / 2 + 3 * Real.pi / 4 =
      (3 * ζ.arg - 3 * Real.pi / 4) + 2 * Real.pi by ring, exp_add_two_pi]
  rw [key, Complex.exp_mul_I (((3 * ζ.arg - 3 * Real.pi / 4 : ℝ) : ℂ)),
    Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h0)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    show (3 * ζ.arg - 3 * Real.pi / 4) / 3 + Real.pi / 4 = ζ.arg by ring,
    Complex.norm_mul_exp_arg_mul_I]

/-- The tripling undoes its inverse. -/
theorem turn_turnInv (ζ : ℂ) : turn (turnInv ζ) = ζ := by
  set β := (ζ * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I)).arg with hβ
  have h := Complex.norm_mul_exp_arg_mul_I (ζ * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← hβ] at h
  rw [turnInv, ← hβ, turn_polar, show 3 * (β / 3 + Real.pi / 4) + Real.pi / 2 =
    β + 5 * Real.pi / 4 by ring, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, h,
    mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show 3 * Real.pi / 4 + 5 * Real.pi / 4 = 0 + 2 * Real.pi by ring, exp_add_two_pi]
  simp

/-- The tripling maps the quarter into the three quarters, and exactly its boundary to the
boundary. -/
theorem turn_mem_sector {ζ : ℂ} (h1 : 0 ≤ ζ.re) (h2 : 0 ≤ ζ.im) :
    ((turn ζ).re ≤ 0 ∨ (turn ζ).im ≤ 0) ∧
      (0 ≤ (turn ζ).re ∧ 0 ≤ (turn ζ).im ↔ ζ.re = 0 ∨ ζ.im = 0) := by
  obtain ⟨ha, hb⟩ := arg_mem_of_quarter h1 h2
  set θ := ζ.arg
  set φ := 3 * θ + Real.pi / 2 with hφ
  have hpi := Real.pi_pos
  have e : turn ζ = (‖ζ‖ : ℂ) * Complex.exp (φ * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, turn_polar]
  have hr : (turn ζ).re = ‖ζ‖ * Real.cos φ := by
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hi : (turn ζ).im = ‖ζ‖ * Real.sin φ := by
    rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h0 := norm_nonneg ζ
  refine ⟨?_, fun ⟨hx, hy⟩ => ?_, fun h => ?_⟩
  · rcases le_total φ (Real.pi + Real.pi / 2) with h | h
    · exact Or.inl (hr ▸ mul_nonpos_of_nonneg_of_nonpos h0
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) h))
    · refine Or.inr (hi ▸ mul_nonpos_of_nonneg_of_nonpos h0 ?_)
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  · by_contra hne
    rw [not_or] at hne
    have hz : ζ ≠ 0 := fun hz => hne.1 (by simp [hz])
    have hpos := norm_pos_iff.2 hz
    have hθ0 : 0 < θ := ha.lt_of_ne fun h => hne.2 (Complex.arg_eq_zero_iff.1 h.symm).2
    have hθ1 : θ < Real.pi / 2 := hb.lt_of_ne fun h => hne.1 (Complex.arg_eq_pi_div_two_iff.1 h).1
    rcases lt_or_ge φ (Real.pi + Real.pi / 2) with h | h
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := φ) (by linarith) h
      rw [hr] at hx
      nlinarith
    · have : Real.sin φ < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      rw [hi] at hy
      nlinarith
  · rcases eq_or_ne ζ 0 with hz | hz
    · simp [hz, turn]
    · rcases h with h | h
      · have hθ : θ = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.2
          ⟨h, h2.lt_of_ne fun h' => hz (Complex.ext h h'.symm)⟩
        rw [hr, hi, hφ, hθ, show 3 * (Real.pi / 2) + Real.pi / 2 = 2 * Real.pi by ring,
          Real.cos_two_pi, Real.sin_two_pi]
        simp
      · have hθ : θ = 0 := Complex.arg_eq_zero_iff.2 ⟨h1, h⟩
        rw [hr, hi, hφ, hθ, show 3 * (0 : ℝ) + Real.pi / 2 = Real.pi / 2 by ring,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp

/-- The inverse of the tripling maps the three quarters into the quarter. -/
theorem turnInv_mem_quarter {ζ : ℂ} (h : ζ.re ≤ 0 ∨ ζ.im ≤ 0) :
    0 ≤ (turnInv ζ).re ∧ 0 ≤ (turnInv ζ).im := by
  set z := ζ * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) with hz
  have hpi := Real.pi_pos
  suffices hmain : ζ = 0 ∨ -(3 * Real.pi / 4) ≤ z.arg ∧ z.arg ≤ 3 * Real.pi / 4 by
    rcases hmain with rfl | ⟨ha, hb⟩
    · simp [turnInv]
    rw [turnInv, ← hz, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith, by linarith⟩),
      mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  refine or_iff_not_imp_left.2 fun h0 => ?_
  have hpos := norm_pos_iff.2 h0
  have hw : ζ = (‖ζ‖ : ℂ) * Complex.exp ((z.arg - 3 * Real.pi / 4 : ℝ) * Complex.I) := by
    have h' := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← hz] at h'
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← mul_div_assoc, h', hz,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hre : ζ.re = ‖ζ‖ * Real.cos (z.arg - 3 * Real.pi / 4) := by
    conv_lhs => rw [hw]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ζ.im = ‖ζ‖ * Real.sin (z.arg - 3 * Real.pi / 4) := by
    conv_lhs => rw [hw]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have key : ∀ ψ : ℝ, 0 < ψ → ψ < Real.pi / 2 →
      ¬ (Real.cos ψ = Real.cos (z.arg - 3 * Real.pi / 4) ∧
        Real.sin ψ = Real.sin (z.arg - 3 * Real.pi / 4)) := by
    rintro ψ hψ0 hψ1 ⟨hc, hs⟩
    have h1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ1⟩
    have h2 := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)
    rcases h with h | h
    · rw [hre, ← hc] at h
      nlinarith
    · rw [him, ← hs] at h
      nlinarith
  refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hgt => ?_⟩
  · exact key (z.arg - 3 * Real.pi / 4 + 2 * Real.pi) (by linarith [Complex.neg_pi_lt_arg z])
      (by linarith) ⟨Real.cos_add_two_pi _, Real.sin_add_two_pi _⟩
  · exact key (z.arg - 3 * Real.pi / 4) (by linarith) (by linarith [Complex.arg_le_pi z]) ⟨rfl, rfl⟩

/-- The tripling is continuous. -/
theorem continuous_turn : Continuous turn := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | h
  · rw [ContinuousAt, show turn 0 = 0 by simp [turn], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_turn]
    simpa using (continuous_norm.tendsto (0 : ℂ))
  · unfold turn
    refine (continuousAt_const.mul (continuousAt_id.pow 3)).div
      (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.pow 2)) ?_
    simpa using h

/-- A map of the plane of `(y₂, y₃)`, acting on `ℝ⁴` with the other coordinates kept. -/
def inPlane (f : ℂ → ℂ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0, y 1, (f (secondCoord y)).re, (f (secondCoord y)).im]

/-- The second complex coordinate after a map of its plane. -/
theorem secondCoord_inPlane (f : ℂ → ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    secondCoord (inPlane f y) = f (secondCoord y) := rfl

/-- A map of the plane that keeps the modulus keeps the norm. -/
theorem norm_inPlane {f : ℂ → ℂ} (hf : ∀ ζ, ‖f ζ‖ = ‖ζ‖) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖inPlane f y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq y, secondCoord_inPlane, hf]
  rfl

/-- Two maps of the plane that undo each other at a point do so after acting on `ℝ⁴`. -/
theorem inPlane_inPlane {f g : ℂ → ℂ} {y : EuclideanSpace ℝ (Fin 4)}
    (h : g (f (secondCoord y)) = secondCoord y) : inPlane g (inPlane f y) = y := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- A continuous map of the plane acts continuously. -/
theorem continuous_inPlane {f : ℂ → ℂ} (hf : Continuous f) : Continuous (inPlane f) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (contDiff_coord 0).continuous
  · exact (contDiff_coord 1).continuous
  · exact Complex.continuous_re.comp (hf.comp continuous_secondCoord)
  · exact Complex.continuous_im.comp (hf.comp continuous_secondCoord)

/-- A map of the plane that is smooth at a point acts smoothly over it. -/
theorem contDiffAt_inPlane {f : ℂ → ℂ} {y : EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ ∞ f (secondCoord y)) : ContDiffAt ℝ ∞ (inPlane f) y := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_coord 0).contDiffAt
  · exact (contDiff_coord 1).contDiffAt
  · exact Complex.reCLM.contDiff.contDiffAt.comp y (hf.comp y contDiff_secondCoord.contDiffAt)
  · exact Complex.imCLM.contDiff.contDiffAt.comp y (hf.comp y contDiff_secondCoord.contDiffAt)

end Kirby.DottedCircle
