/-
A tubular neighbourhood of the round circle adapted to the torus with one hole that it bounds.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel

/-!
# A tube of the unknot that the holed torus crosses in one parallel

The unknot of `ℝ³`, the unit circle of the plane `z = 0`, bounds the torus with one hole
`Knot.handleSurface`, the part `z ≤ 0` of the torus `handleFun = 0`.  Near the unit circle that
torus is the graph of the function

`height x y = √((5 + √(16 - y² (7 + x²)) - x²) / 8) - 1`,

which is negative outside the unit circle and positive inside.  The exponential tube
`(t, a + b i) ↦ (e^a cos t, e^a sin t, b)` of the round circle, with its disc coordinate
contracted into the disc of radius `1 / 10` and then sheared by `z ↦ z + height x y`, is a
tubular neighbourhood of the unknot in which the holed torus is the union of the half-lines
`{t} × [0, ∞)` of the discs.

## Main definitions and results

* `Knot.handleTube`: this tubular neighbourhood of the unknot.
* `Knot.handleTube_mem_handleSurface_iff`: a point of the tube lies on the holed torus if and
  only if its disc coordinate is a real number `≥ 0`.
* `Knot.handleSurface_inter_boundaryTorus_handleTube`: the holed torus meets the boundary torus of
  the tube exactly in the parallel `t ↦ (t, 1)`.
* `Knot.isOfType_handleSurface_exterior`: the part of the holed torus in the exterior of the tube
  is again a surface of genus one with one boundary circle.
* `Knot.mem_boundaryTorus_handleTube_iff_not_isPlanarAt`: its points on the boundary torus are its
  boundary points, the points without a neighbourhood homeomorphic to an open subset of the
  plane.

The last two rest on the homeomorphism `Knot.handleHomeomorph` of `ℝ³`, which carries the torus
`handleFun = 0` onto the torus of revolution and the sheet `z = height x y` onto the front
parametrized by `Surface.capParam`: the part of the holed torus outside the tube corresponds to
the torus of revolution minus the image of an open disc of radius `e^{1 / (10 √2)}`.

This file contains lemmas and the auxiliary maps they are about.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace HandleTube

/-! ### A radial contraction of the plane -/

/-- The radial contraction `w ↦ w / (10 √(1 + ‖w‖²))` of the plane onto the open disc of radius
`1 / 10`. -/
def squeeze (w : ℂ) : ℂ := (10 * √(1 + ‖w‖ ^ 2))⁻¹ • w

/-- The inverse of the radial contraction on the open disc of radius `1 / 10`:
`z ↦ z / √(1 / 100 - ‖z‖²)`. -/
def unsqueeze (z : ℂ) : ℂ := (√(1 / 100 - ‖z‖ ^ 2))⁻¹ • z

theorem sqrt_one_add_pos (w : ℂ) : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ => 1 + ‖w‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ ∞ fun w : ℂ => 10 * √(1 + ‖w‖ ^ 2) :=
    contDiff_const.mul (h1.sqrt fun w => by positivity)
  exact (h2.inv fun w => (mul_pos (by norm_num) (sqrt_one_add_pos w)).ne').smul contDiff_id

theorem squeeze_zero : squeeze 0 = 0 := by simp [squeeze]

theorem norm_squeeze (w : ℂ) : ‖squeeze w‖ = ‖w‖ / (10 * √(1 + ‖w‖ ^ 2)) := by
  have h := sqrt_one_add_pos w
  rw [squeeze, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem norm_sq_squeeze (w : ℂ) : ‖squeeze w‖ ^ 2 = ‖w‖ ^ 2 / (100 * (1 + ‖w‖ ^ 2)) := by
  have h := sqrt_one_add_pos w
  have h2 : √(1 + ‖w‖ ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [norm_squeeze, div_pow, mul_pow, h2]
  norm_num

theorem norm_sq_squeeze_lt (w : ℂ) : ‖squeeze w‖ ^ 2 < 1 / 100 := by
  rw [norm_sq_squeeze, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ‖w‖]

theorem unsqueeze_squeeze (w : ℂ) : unsqueeze (squeeze w) = w := by
  have h := sqrt_one_add_pos w
  have h2 : √(1 + ‖w‖ ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have e : 1 / 100 - ‖squeeze w‖ ^ 2 = ((10 * √(1 + ‖w‖ ^ 2))⁻¹) ^ 2 := by
    rw [norm_sq_squeeze, inv_pow, mul_pow, h2]
    field_simp
    ring
  rw [unsqueeze, e, Real.sqrt_sq (by positivity), squeeze, smul_smul, inv_inv,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem squeeze_injective : Function.Injective squeeze :=
  Function.LeftInverse.injective unsqueeze_squeeze

theorem differentiableAt_unsqueeze {z : ℂ} (h : ‖z‖ ^ 2 < 1 / 100) :
    DifferentiableAt ℝ unsqueeze z := by
  have h1 : DifferentiableAt ℝ (fun z : ℂ => 1 / 100 - ‖z‖ ^ 2) z :=
    (differentiableAt_const _).sub ((contDiff_norm_sq ℝ).differentiable (n := ∞) (by simp) z)
  have h0 : 1 / 100 - ‖z‖ ^ 2 ≠ 0 := by linarith
  exact ((h1.sqrt h0).inv (Real.sqrt_ne_zero'.2 (by linarith))).smul differentiableAt_id

/-- A map whose composite with a differentiable map has injective derivative has injective
derivative. -/
theorem fderiv_injective_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (h : Function.Injective (fderiv ℝ (g ∘ f) x)) :
    Function.Injective (fderiv ℝ f x) := by
  rw [fderiv_comp x hg hf, ContinuousLinearMap.coe_comp] at h
  exact Function.Injective.of_comp h

/-- The derivative of the contraction is injective at every point. -/
theorem fderiv_squeeze_injective (w : ℂ) : Function.Injective (fderiv ℝ squeeze w) := by
  refine fderiv_injective_of_comp (g := unsqueeze)
    (differentiableAt_unsqueeze (norm_sq_squeeze_lt w))
    (contDiff_squeeze.differentiable (by simp) w) ?_
  have e : unsqueeze ∘ squeeze = id := funext unsqueeze_squeeze
  rw [e, fderiv_id]
  exact Function.injective_id

/-! ### The height of the torus over the plane near the unit circle -/

section Height

variable {x y : ℝ}

/-- The square root `√(16 - y² (7 + x²))` in the formula for the height. -/
def root (x y : ℝ) : ℝ := √(16 - y ^ 2 * (7 + x ^ 2))

/-- The height plus one: `√((5 + √(16 - y² (7 + x²)) - x²) / 8)`. -/
def lift (x y : ℝ) : ℝ := √((5 + root x y - x ^ 2) / 8)

/-- The height `√((5 + √(16 - y² (7 + x²)) - x²) / 8) - 1` at which the torus `handleFun = 0`
passes over the point `(x, y)` of the plane, for `(x, y)` near the unit circle. -/
def height (x y : ℝ) : ℝ := lift x y - 1

theorem four_lt (h : x ^ 2 + y ^ 2 < 5 / 4) : 4 < 16 - y ^ 2 * (7 + x ^ 2) := by
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sub_nonneg.2 h.le)]

theorem root_sq (h : x ^ 2 + y ^ 2 < 5 / 4) : root x y ^ 2 = 16 - y ^ 2 * (7 + x ^ 2) :=
  Real.sq_sqrt (by linarith [four_lt h])

theorem two_lt_root (h : x ^ 2 + y ^ 2 < 5 / 4) : 2 < root x y :=
  (Real.lt_sqrt (by norm_num)).2 (by linarith [four_lt h])

theorem root_le_four : root x y ≤ 4 :=
  Real.sqrt_le_iff.2 ⟨by norm_num,
    by nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]⟩

theorem half_lt (h : x ^ 2 + y ^ 2 < 5 / 4) : 9 / 16 < (5 + root x y - x ^ 2) / 8 := by
  have h2 := two_lt_root h
  nlinarith [sq_nonneg y]

theorem lift_sq (h : x ^ 2 + y ^ 2 < 5 / 4) : lift x y ^ 2 = (5 + root x y - x ^ 2) / 8 :=
  Real.sq_sqrt (by linarith [half_lt h])

theorem lt_lift (h : x ^ 2 + y ^ 2 < 5 / 4) : 3 / 4 < lift x y :=
  (Real.lt_sqrt (by norm_num)).2 (by linarith [half_lt h])

theorem lift_le : lift x y ≤ 11 / 10 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [root_le_four (x := x) (y := y), sq_nonneg x]⟩

/-- The value of `handleFun` at distance `b` above the sheet `z = height x y`. -/
theorem handleFun_height_add (h : x ^ 2 + y ^ 2 < 5 / 4) (b : ℝ) :
    handleFun !₂[x, y, height x y + b] =
      8 * b * (2 * lift x y + b) * (2 * root x y + 8 * b * (2 * lift x y + b)) := by
  have hD := root_sq h
  have hg := lift_sq h
  simp only [handleFun, height, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hD + 8 * (2 * (root x y + 8 * b * (2 * lift x y + b)) +
    (8 * lift x y ^ 2 - (5 + root x y - x ^ 2))) * hg

/-- Near the sheet `z = height x y` the torus `handleFun = 0` has no other point over `(x, y)`. -/
theorem handleFun_height_add_eq_zero_iff (h : x ^ 2 + y ^ 2 < 5 / 4) {b : ℝ} (hb : |b| ≤ 1 / 10) :
    handleFun !₂[x, y, height x y + b] = 0 ↔ b = 0 := by
  rw [handleFun_height_add h]
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hD := two_lt_root h
  have hg := lt_lift h
  have hg' := lift_le (x := x) (y := y)
  have h1 : 0 < 2 * lift x y + b := by linarith
  have h2 : 0 < 2 * root x y + 8 * b * (2 * lift x y + b) := by nlinarith
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact absurd h0 h1.ne'
    · exact absurd h0 h2.ne'
  · rintro rfl
    ring

/-- The sheet `z = height x y` lies below the plane `z = 0` outside the unit circle. -/
theorem height_nonpos_iff : height x y ≤ 0 ↔ 1 ≤ x ^ 2 + y ^ 2 := by
  have h7 : (0 : ℝ) < 7 + x ^ 2 := by positivity
  have e1 : height x y ≤ 0 ↔ root x y ≤ 3 + x ^ 2 := by
    rw [height, sub_nonpos, lift, Real.sqrt_le_iff]
    constructor
    · rintro ⟨-, h1⟩
      linarith
    · intro h1
      exact ⟨by norm_num, by linarith⟩
  have e2 : root x y ≤ 3 + x ^ 2 ↔ 16 - y ^ 2 * (7 + x ^ 2) ≤ (3 + x ^ 2) ^ 2 := by
    rw [root, Real.sqrt_le_iff]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨by positivity, h1⟩⟩
  rw [e1, e2]
  constructor
  · intro h1
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos h7 (sub_pos.2 hlt)]
  · intro h1
    nlinarith [mul_nonneg h7.le (sub_nonneg.2 h1)]

/-- On the unit circle the height is zero. -/
theorem height_eq_zero (h : x ^ 2 + y ^ 2 = 1) : height x y = 0 := by
  have e : 16 - y ^ 2 * (7 + x ^ 2) = (3 + x ^ 2) ^ 2 := by
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    rw [hy]
    ring
  have hr : root x y = 3 + x ^ 2 := by
    rw [root, e, Real.sqrt_sq (by positivity)]
  have e2 : (5 + (3 + x ^ 2) - x ^ 2) / 8 = 1 := by ring
  rw [height, lift, hr, e2, Real.sqrt_one, sub_self]

/-- The height is a smooth function of smooth functions with values near the unit circle. -/
theorem contDiffAt_height_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (h : f p ^ 2 + g p ^ 2 < 5 / 4) : ContDiffAt ℝ ∞ (fun q => height (f q) (g q)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => 16 - g q ^ 2 * (7 + f q ^ 2)) p :=
    contDiffAt_const.sub ((hg.pow 2).mul (contDiffAt_const.add (hf.pow 2)))
  have h2 : ContDiffAt ℝ ∞ (fun q => root (f q) (g q)) p := h1.sqrt (by linarith [four_lt h])
  have h3 : ContDiffAt ℝ ∞ (fun q => (5 + root (f q) (g q) - f q ^ 2) / 8) p :=
    ((contDiffAt_const.add h2).sub (hf.pow 2)).div_const 8
  exact (h3.sqrt (by linarith [half_lt h])).sub contDiffAt_const

end Height

/-! ### The shear along the vertical axis -/

/-- The shear `(x, y, z) ↦ (x, y, z + height x y)` of `ℝ³`, which lifts the plane `z = 0` onto
the torus `handleFun = 0` near the unit circle. -/
def shear (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, q 2 + height (q 0) (q 1)]

/-- The inverse shear `(x, y, z) ↦ (x, y, z - height x y)`. -/
def unshear (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, q 2 - height (q 0) (q 1)]

theorem unshear_shear (q : EuclideanSpace ℝ (Fin 3)) : unshear (shear q) = q := by
  ext j
  fin_cases j <;> simp [shear, unshear]

theorem differentiableAt_unshear {q : EuclideanSpace ℝ (Fin 3)} (h : q 0 ^ 2 + q 1 ^ 2 < 5 / 4) :
    DifferentiableAt ℝ unshear q := by
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q j) q :=
    (contDiff_euclidean.1 contDiff_id j).contDiffAt
  have hh : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => height (q 0) (q 1)) q :=
    (contDiffAt_height_comp (hc 0) (hc 1) h).differentiableAt (by simp)
  rw [differentiableAt_euclidean]
  intro j
  fin_cases j
  · exact (hc 0).differentiableAt (by simp)
  · exact (hc 1).differentiableAt (by simp)
  · exact ((hc 2).differentiableAt (by simp)).sub hh

/-! ### The tube -/

/-- The exponential tube of the round circle with its disc coordinate contracted into the disc of
radius `1 / 10`. -/
def thinFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := ExpTube.tubeFun (p.1, squeeze p.2)

/-- The thin exponential tube sheared onto the torus `handleFun = 0`: the parametrization of a
tubular neighbourhood of the round circle whose real half-planes `w ∈ ℝ`, `0 ≤ w` make up the part
of the holed torus in the tube. -/
def tubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := shear (thinFun p)

theorem thinFun_apply_two (p : ℝ × ℂ) : thinFun p 2 = (squeeze p.2).im := rfl

theorem norm_squeeze_lt (w : ℂ) : ‖squeeze w‖ < 1 / 10 := by
  have h := norm_sq_squeeze_lt w
  nlinarith [norm_nonneg (squeeze w)]

theorem abs_im_squeeze_le (w : ℂ) : |(squeeze w).im| ≤ 1 / 10 :=
  (Complex.abs_im_le_norm _).trans (norm_squeeze_lt w).le

theorem thinFun_sq_add_sq (p : ℝ × ℂ) :
    thinFun p 0 ^ 2 + thinFun p 1 ^ 2 = Real.exp (squeeze p.2).re ^ 2 :=
  ExpTube.tubeFun_sq_add_sq (p.1, squeeze p.2)

/-- The thin tube stays within distance `√5 / 2` of the vertical axis. -/
theorem thinFun_sq_add_sq_lt (p : ℝ × ℂ) : thinFun p 0 ^ 2 + thinFun p 1 ^ 2 < 5 / 4 := by
  rw [thinFun_sq_add_sq]
  have h1 : (squeeze p.2).re < 1 / 10 :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt (norm_squeeze_lt p.2)
  have h2 : Real.exp (squeeze p.2).re ^ 2 = Real.exp ((2 : ℕ) * (squeeze p.2).re) :=
    (Real.exp_nat_mul _ 2).symm
  have h3 : Real.exp ((2 : ℕ) * (squeeze p.2).re) < Real.exp (1 / 5) :=
    Real.exp_lt_exp.2 (by push_cast; linarith)
  have h4 : Real.exp (1 / 5) < 1 / (1 - 1 / 5) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  rw [h2]
  refine h3.trans (h4.trans_le ?_)
  norm_num

theorem contDiff_thinFun : ContDiff ℝ ∞ thinFun :=
  ExpTube.contDiff_tubeFun.comp (contDiff_fst.prodMk (contDiff_squeeze.comp contDiff_snd))

theorem unshear_tubeFun (p : ℝ × ℂ) : unshear (tubeFun p) = thinFun p := unshear_shear _

/-- The tube is smooth. -/
theorem contDiff_tubeFun : ContDiff ℝ ∞ tubeFun := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ fun p => thinFun p j := contDiff_euclidean.1 contDiff_thinFun j
  have hh : ContDiff ℝ ∞ fun p => height (thinFun p 0) (thinFun p 1) :=
    contDiff_iff_contDiffAt.2 fun p =>
      contDiffAt_height_comp (hc 0).contDiffAt (hc 1).contDiffAt (thinFun_sq_add_sq_lt p)
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact hc 0
  · exact hc 1
  · exact (hc 2).add hh

/-- The tube has period `2π` in the circle variable. -/
theorem tubeFun_add_two_pi (t : ℝ) (w : ℂ) : tubeFun (t + 2 * Real.pi, w) = tubeFun (t, w) := by
  rw [tubeFun, tubeFun, thinFun, thinFun, ExpTube.tubeFun_add_two_pi]

/-- On `ℝ × {0}` the tube is the round circle. -/
theorem tubeFun_zero (t : ℝ) : tubeFun (t, 0) = unknotCurve t := by
  have h : thinFun (t, 0) = unknotCurve t := by
    rw [thinFun, squeeze_zero]
    exact ExpTube.tubeFun_zero t
  have h0 : height (Real.cos t) (Real.sin t) = 0 := height_eq_zero (Real.cos_sq_add_sin_sq t)
  rw [tubeFun, h]
  ext j
  fin_cases j <;> simp [shear, unknotCurve, h0]

/-- Two points with the same image under the tube have the same disc coordinate, and their circle
coordinates differ by a multiple of `2π`. -/
theorem tubeFun_injective {p q : ℝ × ℂ} (h : tubeFun p = tubeFun q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  have h' : thinFun p = thinFun q := by rw [← unshear_tubeFun, ← unshear_tubeFun, h]
  obtain ⟨h1, h2⟩ := ExpTube.tubeFun_injective h'
  exact ⟨squeeze_injective h1, h2⟩

theorem tubeFun_apply_zero (p : ℝ × ℂ) : tubeFun p 0 = thinFun p 0 := rfl

theorem tubeFun_apply_one (p : ℝ × ℂ) : tubeFun p 1 = thinFun p 1 := rfl

theorem tubeFun_apply_two (p : ℝ × ℂ) :
    tubeFun p 2 = thinFun p 2 + height (thinFun p 0) (thinFun p 1) := rfl

/-- The derivative of the thin exponential tube is injective at every point. -/
theorem fderiv_thinFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ thinFun p) := by
  have hf : HasFDerivAt squeeze (fderiv ℝ squeeze p.2) p.2 :=
    (contDiff_squeeze.differentiable (by simp) p.2).hasFDerivAt
  have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ squeeze p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hf.comp p hasFDerivAt_snd)
  have hT : HasFDerivAt ExpTube.tubeFun (fderiv ℝ ExpTube.tubeFun (p.1, squeeze p.2))
      (p.1, squeeze p.2) :=
    (ExpTube.contDiff_tubeFun.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt thinFun _ p := hT.comp p hG
  rw [hcomp.fderiv]
  refine (ExpTube.fderiv_tubeFun_injective _).comp ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : fderiv ℝ squeeze p.2 v.2 = 0 := congrArg Prod.snd hv
  exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (fderiv_squeeze_injective p.2) _ h2)

/-- The derivative of the tube is injective at every point. -/
theorem fderiv_tubeFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ tubeFun p) := by
  refine fderiv_injective_of_comp (g := unshear)
    (differentiableAt_unshear (thinFun_sq_add_sq_lt p))
    (contDiff_tubeFun.differentiable (by simp) p) ?_
  have e : unshear ∘ tubeFun = thinFun := funext unshear_tubeFun
  rw [e]
  exact fderiv_thinFun_injective p

/-- A point of the tube lies on the torus `handleFun = 0` if and only if its disc coordinate is
real. -/
theorem handleFun_tubeFun_eq_zero_iff (t : ℝ) (w : ℂ) :
    handleFun (tubeFun (t, w)) = 0 ↔ w.im = 0 := by
  have e : tubeFun (t, w) = !₂[thinFun (t, w) 0, thinFun (t, w) 1,
      height (thinFun (t, w) 0) (thinFun (t, w) 1) + (squeeze w).im] := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact add_comm _ _
  have hc : 0 < (10 * √(1 + ‖w‖ ^ 2))⁻¹ := by
    have := sqrt_one_add_pos w
    positivity
  have him : (squeeze w).im = (10 * √(1 + ‖w‖ ^ 2))⁻¹ * w.im := by simp [squeeze]
  rw [e, handleFun_height_add_eq_zero_iff (thinFun_sq_add_sq_lt (t, w)) (abs_im_squeeze_le w),
    him]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hc.ne', fun h => by rw [h, mul_zero]⟩

/-- The points of the tube on the holed torus `handleSurface` are those whose disc coordinate is
a real number `≥ 0`. -/
theorem tubeFun_mem_handleSurface_iff (t : ℝ) (w : ℂ) :
    tubeFun (t, w) ∈ handleSurface ↔ w.im = 0 ∧ 0 ≤ w.re := by
  have hsq := thinFun_sq_add_sq (t, w)
  have hc : 0 < (10 * √(1 + ‖w‖ ^ 2))⁻¹ := by
    have := sqrt_one_add_pos w
    positivity
  have him : (squeeze w).im = (10 * √(1 + ‖w‖ ^ 2))⁻¹ * w.im := by simp [squeeze]
  have hre : (squeeze w).re = (10 * √(1 + ‖w‖ ^ 2))⁻¹ * w.re := by simp [squeeze]
  have h2 (h : w.im = 0) : tubeFun (t, w) 2 ≤ 0 ↔ 0 ≤ w.re := by
    have hz : (squeeze w).im = 0 := by rw [him, h, mul_zero]
    have e2 : tubeFun (t, w) 2 = height (thinFun (t, w) 0) (thinFun (t, w) 1) := by
      rw [tubeFun_apply_two, thinFun_apply_two, hz, zero_add]
    rw [e2, height_nonpos_iff, hsq]
    constructor
    · intro h1
      have h3 : 0 ≤ (squeeze w).re := by
        by_contra hneg
        rw [not_le] at hneg
        have h4 : Real.exp (squeeze w).re < Real.exp 0 := Real.exp_lt_exp.2 hneg
        rw [Real.exp_zero] at h4
        nlinarith [Real.exp_pos (squeeze w).re]
      rw [hre] at h3
      exact nonneg_of_mul_nonneg_right h3 hc
    · intro h1
      have h3 : 0 ≤ (squeeze w).re := by
        rw [hre]
        exact mul_nonneg hc.le h1
      have h4 : 1 ≤ Real.exp (squeeze w).re := Real.one_le_exp h3
      nlinarith
  show handleFun (tubeFun (t, w)) = 0 ∧ tubeFun (t, w) 2 ≤ 0 ↔ _
  rw [handleFun_tubeFun_eq_zero_iff]
  exact ⟨fun h => ⟨h.1, (h2 h.1).1 h.2⟩, fun h => ⟨h.1, (h2 h.1).2 h.2⟩⟩

/-! ### The sheet of the torus through the tube, and a disc of the torus of revolution -/

open Metric Set

/-- The radius `1 / (10 √2)` of the image of the unit disc under the contraction. -/
def rim : ℝ := (10 * √2)⁻¹

theorem rim_pos : 0 < rim := by
  unfold rim
  positivity

theorem rim_sq : rim ^ 2 = 1 / 200 := by
  rw [rim, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem rim_lt : rim < 1 / 10 := by
  nlinarith [rim_sq, rim_pos]

theorem norm_squeeze_lt_rim_iff (w : ℂ) : ‖squeeze w‖ < rim ↔ ‖w‖ < 1 := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) rim_pos.le two_ne_zero, norm_sq_squeeze, rim_sq,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro h
    nlinarith [norm_nonneg w]
  · intro h
    nlinarith [norm_nonneg w]

theorem norm_squeeze_eq_rim_iff (w : ℂ) : ‖squeeze w‖ = rim ↔ ‖w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) rim_pos.le, norm_sq_squeeze, rim_sq,
    div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro h
    have h1 : ‖w‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).1 h1
  · intro h
    rw [h]
    norm_num

theorem squeeze_unsqueeze {z : ℂ} (h : ‖z‖ ^ 2 < 1 / 100) : squeeze (unsqueeze z) = z := by
  have hd : 0 < 1 / 100 - ‖z‖ ^ 2 := by linarith
  have hs : 0 < √(1 / 100 - ‖z‖ ^ 2) := Real.sqrt_pos.2 hd
  have hs2 : √(1 / 100 - ‖z‖ ^ 2) ^ 2 = 1 / 100 - ‖z‖ ^ 2 := Real.sq_sqrt hd.le
  have hn : ‖unsqueeze z‖ = ‖z‖ / √(1 / 100 - ‖z‖ ^ 2) := by
    rw [unsqueeze, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have e : 1 + ‖unsqueeze z‖ ^ 2 = ((10 * √(1 / 100 - ‖z‖ ^ 2))⁻¹) ^ 2 := by
    rw [hn, div_pow, inv_pow, mul_pow, hs2]
    have hz : ‖z‖ ^ 2 = 1 / 100 - (1 / 100 - ‖z‖ ^ 2) := by ring
    generalize 1 / 100 - ‖z‖ ^ 2 = d at hd hz ⊢
    have hd' : d ≠ 0 := hd.ne'
    rw [hz]
    field_simp
    ring
  have e2 : ∀ s : ℝ, 0 < s → (10 * (10 * s)⁻¹)⁻¹ * s⁻¹ = 1 := by
    intro s hs
    field_simp
  rw [squeeze, e, Real.sqrt_sq (by positivity), unsqueeze, smul_smul, e2 _ hs, one_smul]

theorem shear_injective : Function.Injective shear :=
  Function.LeftInverse.injective unshear_shear

/-- The point of the torus `handleFun = 0` over the point `v` of the plane, near the unit
circle. -/
def sheet (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, height (v 0) (v 1)]

/-- The homeomorphism `handleHomeomorph` carries the sheet onto the front of the torus of
revolution. -/
theorem handleHomeomorph_sheet (v : EuclideanSpace ℝ (Fin 2)) :
    handleHomeomorph (sheet v) = Surface.capParam v := by
  have e : √8 / 3 * (1 + (height (v 0) (v 1))) =
      √(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) / 3 := by
    have h1 : √8 * √((5 + root (v 0) (v 1) - v 0 ^ 2) / 8) =
        √(5 + root (v 0) (v 1) - v 0 ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    rw [height, lift, add_sub_cancel, div_mul_eq_mul_div, h1, root]
  show Surface.point₃ (√8 / 3 * (1 + height (v 0) (v 1))) (v 0 / 3)
    (v 1 * √(7 + v 0 ^ 2) / 9) = _
  rw [e]
  rfl

/-- A point of the tube whose disc coordinate is real lies on the sheet. -/
theorem tubeFun_eq_sheet {t : ℝ} {w : ℂ} (h : w.im = 0) :
    tubeFun (t, w) = sheet (Surface.planePoint (thinFun (t, w) 0) (thinFun (t, w) 1)) := by
  have hz : (squeeze w).im = 0 := by
    simp [squeeze, h]
  ext j
  fin_cases j
  · rfl
  · rfl
  · show thinFun (t, w) 2 + height (thinFun (t, w) 0) (thinFun (t, w) 1) = _
    rw [thinFun_apply_two, hz, zero_add]
    rfl

/-- The distance from the vertical axis of a point of the thin tube. -/
theorem norm_planePoint_thinFun (p : ℝ × ℂ) :
    ‖Surface.planePoint (thinFun p 0) (thinFun p 1)‖ = Real.exp (squeeze p.2).re := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le, Surface.norm_sq_fin_two]
  exact thinFun_sq_add_sq p

/-- Every point of the sheet over the points `v` of the plane with `1 ≤ ‖v‖` and
`log ‖v‖ < 1 / 10` is a point of the tube with a real disc coordinate `w ≥ 0`, and the norm of
the contracted disc coordinate is `log ‖v‖`. -/
theorem exists_tubeFun_eq_sheet {v : EuclideanSpace ℝ (Fin 2)} (h1 : 1 ≤ ‖v‖)
    (h2 : Real.log ‖v‖ < 1 / 10) :
    ∃ (t : ℝ) (w : ℂ), ‖squeeze w‖ = Real.log ‖v‖ ∧ tubeFun (t, w) = sheet v := by
  have hv : 0 < ‖v‖ := by linarith
  have ha : 0 ≤ Real.log ‖v‖ := Real.log_nonneg h1
  have hz : ‖((Real.log ‖v‖ : ℝ) : ℂ)‖ ^ 2 < 1 / 100 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha]
    nlinarith
  obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq (x := v 0 / ‖v‖) (y := v 1 / ‖v‖) (by
    rw [div_pow, div_pow, ← add_div, ← Surface.norm_sq_fin_two]
    exact div_self (by positivity))
  have hsq : squeeze (unsqueeze ((Real.log ‖v‖ : ℝ) : ℂ)) = ((Real.log ‖v‖ : ℝ) : ℂ) :=
    squeeze_unsqueeze hz
  refine ⟨t, unsqueeze ((Real.log ‖v‖ : ℝ) : ℂ), ?_, ?_⟩
  · rw [hsq, Complex.norm_real, Real.norm_of_nonneg ha]
  · have e : thinFun (t, unsqueeze ((Real.log ‖v‖ : ℝ) : ℂ)) = !₂[v 0, v 1, 0] := by
      rw [thinFun]
      show ExpTube.tubeFun (t, squeeze (unsqueeze ((Real.log ‖v‖ : ℝ) : ℂ))) = _
      rw [hsq]
      ext j
      fin_cases j
      · show Real.exp ((Real.log ‖v‖ : ℝ) : ℂ).re * Real.cos t = v 0
        rw [Complex.ofReal_re, Real.exp_log hv, hc, mul_div_cancel₀ _ hv.ne']
      · show Real.exp ((Real.log ‖v‖ : ℝ) : ℂ).re * Real.sin t = v 1
        rw [Complex.ofReal_re, Real.exp_log hv, hs, mul_div_cancel₀ _ hv.ne']
      · show ((Real.log ‖v‖ : ℝ) : ℂ).im = 0
        exact Complex.ofReal_im _
    rw [tubeFun, e]
    ext j
    fin_cases j <;> simp [shear, sheet]

/-! ### A disc of the torus of revolution -/

/-- The open embedding of the plane onto the front of the torus of revolution: the radial
contraction of the plane onto the disc of radius `3 / 2`, followed by the parametrization
`Surface.capParam`. -/
def capDisc₀ (p : EuclideanSpace ℝ (Fin 2)) : Surface.standard 1 :=
  ⟨Surface.capParam (Surface.radialShrink p),
    (Surface.capParam_mem (Surface.norm_radialShrink_lt p)).1⟩

theorem isOpenEmbedding_capDisc₀ : Topology.IsOpenEmbedding capDisc₀ := by
  have hW : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 5 / 9 < q 0 ^ 2 + q 1 ^ 2} := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    exact (isOpen_lt continuous_const h0).inter
      (isOpen_lt continuous_const ((h0.pow 2).add (h1.pow 2)))
  have hW' : IsOpen {q : Surface.standard 1 | (q : EuclideanSpace ℝ (Fin 3)) ∈
      {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 5 / 9 < q 0 ^ 2 + q 1 ^ 2} ∧
      ‖Surface.capChart q‖ < 3 / 2} :=
    (hW.preimage continuous_subtype_val).inter
      (isOpen_lt (Surface.continuous_capChart.comp continuous_subtype_val).norm continuous_const)
  refine Surface.isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun q : Surface.standard 1 => Surface.radialStretch (Surface.capChart q)) hW'
    ?_ ?_ ?_ ?_ ?_
  · exact Continuous.subtype_mk
      (Surface.continuous_capParam.comp Surface.continuous_radialShrink) _
  · exact Surface.continuousOn_radialStretch.comp
      (Surface.continuous_capChart.comp continuous_subtype_val).continuousOn fun q hq => hq.2
  · intro p
    refine ⟨(Surface.capParam_mem (Surface.norm_radialShrink_lt p)).2, ?_⟩
    change ‖Surface.capChart (Surface.capParam (Surface.radialShrink p))‖ < 3 / 2
    rw [Surface.capChart_capParam]
    exact Surface.norm_radialShrink_lt p
  · intro p
    change Surface.radialStretch (Surface.capChart (Surface.capParam (Surface.radialShrink p))) = p
    rw [Surface.capChart_capParam, Surface.radialStretch_radialShrink]
  · rintro q ⟨hqW, hq⟩
    apply Subtype.ext
    change Surface.capParam (Surface.radialShrink (Surface.radialStretch (Surface.capChart q))) = q
    rw [Surface.radialShrink_radialStretch hq, Surface.capParam_capChart ⟨q.2, hqW⟩]

/-- The open embedding `capDisc₀` precomposed with the homothety of ratio `ρ`. -/
def capDisc (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Surface.standard 1 := capDisc₀ (ρ • p)

theorem isOpenEmbedding_capDisc {ρ : ℝ} (hρ : ρ ≠ 0) : Topology.IsOpenEmbedding (capDisc ρ) :=
  isOpenEmbedding_capDisc₀.comp (Homeomorph.smulOfNeZero ρ hρ).isOpenEmbedding

theorem norm_radialShrink_smul {ρ : ℝ} (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖Surface.radialShrink (ρ • p)‖ = 3 * (ρ * ‖p‖) / (1 + 2 * (ρ * ‖p‖)) := by
  rw [Surface.norm_radialShrink, norm_smul, Real.norm_of_nonneg hρ.le]

theorem norm_radialShrink_smul_lt_iff {ρ : ℝ} (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖Surface.radialShrink (ρ • p)‖ < 3 * ρ / (1 + 2 * ρ) ↔ ‖p‖ < 1 := by
  rw [norm_radialShrink_smul hρ, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hge)]
  · intro h
    nlinarith [mul_pos hρ (sub_pos.2 h)]

theorem norm_radialShrink_smul_eq_iff {ρ : ℝ} (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖Surface.radialShrink (ρ • p)‖ = 3 * ρ / (1 + 2 * ρ) ↔ ‖p‖ = 1 := by
  rw [norm_radialShrink_smul hρ, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h1 : 3 * ρ * (‖p‖ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · linarith
  · intro h
    rw [h]
    ring

theorem three_mul_div_lt {ρ : ℝ} (hρ : 0 < ρ) : 3 * ρ / (1 + 2 * ρ) < 3 / 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The open embedding `capDisc ρ` carries the open unit disc onto the image under
`Surface.capParam` of the open disc of radius `3 ρ / (1 + 2 ρ)`. -/
theorem capDisc_image_ball {ρ : ℝ} (hρ : 0 < ρ) :
    capDisc ρ '' ball 0 1 = {q : Surface.standard 1 | (q : EuclideanSpace ℝ (Fin 3)) ∈
      Surface.capParam '' ball 0 (3 * ρ / (1 + 2 * ρ))} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Surface.radialShrink (ρ • p),
      mem_ball_zero_iff.2 ((norm_radialShrink_smul_lt_iff hρ p).2 (mem_ball_zero_iff.1 hp)), rfl⟩
  · rintro ⟨v, hv, hvq⟩
    rw [mem_ball_zero_iff] at hv
    have hv' : ‖v‖ < 3 / 2 := hv.trans (three_mul_div_lt hρ)
    have e : ρ • (ρ⁻¹ • Surface.radialStretch v) = Surface.radialStretch v :=
      smul_inv_smul₀ hρ.ne' _
    refine ⟨ρ⁻¹ • Surface.radialStretch v, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← norm_radialShrink_smul_lt_iff hρ, e,
        Surface.radialShrink_radialStretch hv']
      exact hv
    · apply Subtype.ext
      show Surface.capParam (Surface.radialShrink (ρ • (ρ⁻¹ • Surface.radialStretch v))) = q
      rw [e, Surface.radialShrink_radialStretch hv', hvq]

/-- The open embedding `capDisc ρ` carries the unit circle onto the image under
`Surface.capParam` of the circle of radius `3 ρ / (1 + 2 ρ)`. -/
theorem capDisc_image_sphere {ρ : ℝ} (hρ : 0 < ρ) :
    capDisc ρ '' sphere 0 1 = {q : Surface.standard 1 | (q : EuclideanSpace ℝ (Fin 3)) ∈
      Surface.capParam '' sphere 0 (3 * ρ / (1 + 2 * ρ))} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Surface.radialShrink (ρ • p), mem_sphere_zero_iff_norm.2
      ((norm_radialShrink_smul_eq_iff hρ p).2 (mem_sphere_zero_iff_norm.1 hp)), rfl⟩
  · rintro ⟨v, hv, hvq⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have hv' : ‖v‖ < 3 / 2 := hv.trans_lt (three_mul_div_lt hρ)
    have e : ρ • (ρ⁻¹ • Surface.radialStretch v) = Surface.radialStretch v :=
      smul_inv_smul₀ hρ.ne' _
    refine ⟨ρ⁻¹ • Surface.radialStretch v, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← norm_radialShrink_smul_eq_iff hρ, e,
        Surface.radialShrink_radialStretch hv']
      exact hv
    · apply Subtype.ext
      show Surface.capParam (Surface.radialShrink (ρ • (ρ⁻¹ • Surface.radialStretch v))) = q
      rw [e, Surface.radialShrink_radialStretch hv', hvq]

theorem one_lt_exp_rim : 1 < Real.exp rim := Real.one_lt_exp_iff.2 rim_pos

theorem exp_rim_lt : Real.exp rim < 5 / 4 := by
  have h1 : Real.exp rim < Real.exp (1 / 5) := Real.exp_lt_exp.2 (by linarith [rim_lt])
  have h2 : Real.exp (1 / 5) < 1 / (1 - 1 / 5) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  refine h1.trans (h2.trans_le ?_)
  norm_num

/-- The ratio `ρ` with `3 ρ / (1 + 2 ρ) = e^{rim}`. -/
def rho : ℝ := Real.exp rim / (3 - 2 * Real.exp rim)

theorem rho_pos : 0 < rho := by
  have h := exp_rim_lt
  have h' := one_lt_exp_rim
  unfold rho
  exact div_pos (by linarith) (by linarith)

theorem three_mul_rho : 3 * rho / (1 + 2 * rho) = Real.exp rim := by
  have h := exp_rim_lt
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 3 - 2 * Real.exp rim := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd]
    linarith
  have hR : Real.exp rim = (3 - d) / 2 := by
    rw [hd]
    ring
  have hrho : rho = (3 - d) / 2 / d := by rw [rho, ← hd, hR]
  have e : 1 + 2 * ((3 - d) / 2 / d) = 3 / d := by
    field_simp
    ring
  rw [hrho, hR, e]
  field_simp

theorem squeeze_one_re : (squeeze 1).re = rim := by
  have h3 : (squeeze 1).re = (10 * √(1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ * (1 : ℂ).re := by
    rw [squeeze, Complex.real_smul, Complex.re_ofReal_mul]
  rw [h3, Complex.one_re, mul_one, norm_one, one_pow, rim]
  norm_num

end HandleTube

/-- The handle tube of the unknot of `ℝ³`: a tubular neighbourhood of the round circle in which
the holed torus `Knot.handleSurface` is the union of the half-planes `{t} × [0, ∞)`. -/
def handleTube : Tube unknot where
  toFun _ := HandleTube.tubeFun
  contMDiff' _ := Tube.contMDiff_of_contDiff HandleTube.contDiff_tubeFun
  periodic' _ t w := HandleTube.tubeFun_add_two_pi t w
  mfderiv_injective' _ p := by
    rw [Tube.mfderiv_eq_fderiv_of_euclidean]
    exact HandleTube.fderiv_tubeFun_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, HandleTube.tubeFun_injective h⟩
  core' _ t := HandleTube.tubeFun_zero t

/-- A point of the handle tube lies on the holed torus if and only if its disc coordinate is a
real number `≥ 0`. -/
theorem handleTube_mem_handleSurface_iff (t : ℝ) (w : ℂ) :
    handleTube 0 (t, w) ∈ handleSurface ↔ w.im = 0 ∧ 0 ≤ w.re :=
  HandleTube.tubeFun_mem_handleSurface_iff t w

/-- The holed torus meets the boundary torus of the handle tube exactly in the parallel of the
tube. -/
theorem handleSurface_inter_boundaryTorus_handleTube :
    handleSurface ∩ handleTube.boundaryTorus 0 = Set.range fun t : ℝ => handleTube 0 (t, 1) := by
  ext q
  constructor
  · rintro ⟨hq, p, ⟨-, hp⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (handleTube_mem_handleSurface_iff p.1 p.2).1 hq
    have hn : ‖p.2‖ = 1 := by simpa using hp
    have hw : p.2 = 1 := by
      have h3 : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simpa using h1)
      rw [h3, Complex.norm_real, Real.norm_of_nonneg h2] at hn
      rw [h3, hn, Complex.ofReal_one]
    exact ⟨p.1, by rw [← hw]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(handleTube_mem_handleSurface_iff t 1).2 ⟨Complex.one_im, by simp⟩,
      (t, 1), ⟨trivial, by simp⟩, rfl⟩

/-- The parallel of the handle tube runs outside the unit circle. -/
theorem one_lt_sq_add_sq_handleTube (t : ℝ) :
    1 < handleTube 0 (t, 1) 0 ^ 2 + handleTube 0 (t, 1) 1 ^ 2 := by
  have h : handleTube 0 (t, 1) 0 ^ 2 + handleTube 0 (t, 1) 1 ^ 2 =
      Real.exp (HandleTube.squeeze 1).re ^ 2 := HandleTube.thinFun_sq_add_sq (t, 1)
  have hre : (0 : ℝ) < (HandleTube.squeeze 1).re := by
    have h2 := HandleTube.sqrt_one_add_pos 1
    have h3 : (HandleTube.squeeze 1).re = (10 * √(1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ * (1 : ℂ).re := by
      rw [HandleTube.squeeze, Complex.real_smul, Complex.re_ofReal_mul]
    rw [h3, Complex.one_re, mul_one]
    positivity
  have h1 : 1 < Real.exp (HandleTube.squeeze 1).re := Real.one_lt_exp_iff.2 hre
  rw [h]
  nlinarith

/-! ### The holed torus outside the handle tube -/

open HandleTube Metric Set

theorem mem_openTube_handleTube_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ handleTube.openTube ↔ ∃ (t : ℝ) (w : ℂ), ‖w‖ < 1 ∧ tubeFun (t, w) = q := by
  constructor
  · intro h
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := Set.mem_iUnion.1 h
    exact ⟨p.1, p.2, mem_ball_zero_iff.1 hp, rfl⟩
  · rintro ⟨t, w, hw, rfl⟩
    exact Set.mem_iUnion.2 ⟨0, (t, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, rfl⟩

theorem mem_boundaryTorus_handleTube_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ handleTube.boundaryTorus 0 ↔ ∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ tubeFun (t, w) = q := by
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨p.1, p.2, mem_sphere_zero_iff_norm.1 hp, rfl⟩
  · rintro ⟨t, w, hw, rfl⟩
    exact ⟨(t, w), ⟨trivial, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩

/-- The homeomorphism `handleHomeomorph` carries the part of the holed torus in the exterior of
the handle tube onto the torus of revolution with the open disc
`Surface.capParam '' ball 0 e^{rim}` removed. -/
theorem exterior_handleTube_and_handleSurface_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (q ∈ handleTube.exterior ∧ q ∈ handleSurface) ↔
      (handleHomeomorph q ∈ Surface.standard 1 ∧
        handleHomeomorph q ∉ Surface.capParam '' ball 0 (Real.exp rim)) := by
  rw [handleHomeomorph_mem_standard_iff]
  constructor
  · rintro ⟨hext, hq0, hq2⟩
    refine ⟨hq0, ?_⟩
    rintro ⟨v, hv, hvq⟩
    have hqv : q = sheet v := handleHomeomorph.injective (by rw [handleHomeomorph_sheet, hvq])
    rw [mem_ball_zero_iff] at hv
    have h1 : 1 ≤ ‖v‖ := by
      have h3 : height (v 0) (v 1) ≤ 0 := by
        rw [hqv] at hq2
        exact hq2
      rw [height_nonpos_iff, ← Surface.norm_sq_fin_two] at h3
      nlinarith [norm_nonneg v]
    have h2 : Real.log ‖v‖ < rim := by
      rw [Real.log_lt_iff_lt_exp (by linarith)]
      exact hv
    obtain ⟨t, w, hw, hwv⟩ := exists_tubeFun_eq_sheet h1 (h2.trans rim_lt)
    apply hext
    rw [mem_openTube_handleTube_iff]
    exact ⟨t, w, (norm_squeeze_lt_rim_iff w).1 (by rw [hw]; exact h2), by rw [hwv, hqv]⟩
  · rintro ⟨hq0, hnot⟩
    have hq2 : q 2 ≤ 0 := by
      by_contra hpos
      apply hnot
      have h1 : handleHomeomorph q ∈ Surface.capParam '' ball 0 1 := by
        rw [Surface.mem_image_capParam_ball_iff ((handleHomeomorph_mem_standard_iff q).2 hq0),
          ← not_le, handleHomeomorph_zero_le_iff]
        exact hpos
      exact image_mono (ball_subset_ball one_lt_exp_rim.le) h1
    refine ⟨?_, hq0, hq2⟩
    intro hopen
    rw [mem_openTube_handleTube_iff] at hopen
    obtain ⟨t, w, hw, rfl⟩ := hopen
    have him : w.im = 0 := (handleFun_tubeFun_eq_zero_iff t w).1 hq0
    apply hnot
    refine ⟨Surface.planePoint (thinFun (t, w) 0) (thinFun (t, w) 1), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_planePoint_thinFun]
      exact Real.exp_lt_exp.2 (lt_of_le_of_lt
        ((le_abs_self _).trans (Complex.abs_re_le_norm _)) ((norm_squeeze_lt_rim_iff w).2 hw))
    · rw [← handleHomeomorph_sheet, ← tubeFun_eq_sheet him]

/-- Under `handleHomeomorph` the points of the holed torus on the boundary torus of the handle
tube correspond to the points of the circle `Surface.capParam '' sphere 0 e^{rim}`. -/
theorem mem_boundaryTorus_handleTube_iff_capParam {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ handleSurface) :
    q ∈ handleTube.boundaryTorus 0 ↔
      handleHomeomorph q ∈ Surface.capParam '' sphere 0 (Real.exp rim) := by
  constructor
  · intro hb
    have h1 : q ∈ handleSurface ∩ handleTube.boundaryTorus 0 := ⟨hq, hb⟩
    rw [handleSurface_inter_boundaryTorus_handleTube] at h1
    obtain ⟨t, rfl⟩ := h1
    refine ⟨Surface.planePoint (thinFun (t, 1) 0) (thinFun (t, 1) 1), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_planePoint_thinFun]
      show Real.exp (squeeze 1).re = _
      rw [squeeze_one_re]
    · rw [← handleHomeomorph_sheet, ← tubeFun_eq_sheet Complex.one_im]
      rfl
  · rintro ⟨v, hv, hvq⟩
    have hqv : q = sheet v := handleHomeomorph.injective (by rw [handleHomeomorph_sheet, hvq])
    rw [mem_sphere_zero_iff_norm] at hv
    have h1 : 1 ≤ ‖v‖ := by
      rw [hv]
      exact one_lt_exp_rim.le
    have h2 : Real.log ‖v‖ = rim := by rw [hv, Real.log_exp]
    obtain ⟨t, w, hw, hwv⟩ := exists_tubeFun_eq_sheet h1 (by rw [h2]; exact rim_lt)
    rw [mem_boundaryTorus_handleTube_iff]
    exact ⟨t, w, (norm_squeeze_eq_rim_iff w).1 (hw.trans h2), by rw [hwv, hqv]⟩

theorem mem_compl_capDisc_iff (Q : Surface.standard 1) :
    Q ∈ ((⋃ _j : Fin 1, capDisc rho '' ball 0 1) ∪
        ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ ↔
      (Q : EuclideanSpace ℝ (Fin 3)) ∉ Surface.capParam '' ball 0 (Real.exp rim) := by
  rw [Set.iUnion_const, Finset.coe_empty, Set.union_empty, capDisc_image_ball rho_pos,
    three_mul_rho]
  rfl

theorem symm_mem_exterior_handleTube_and_handleSurface
    (y : ↥((⋃ _j : Fin 1, capDisc rho '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ) :
    handleHomeomorph.symm (y : Surface.standard 1) ∈ handleTube.exterior ∧
      handleHomeomorph.symm (y : Surface.standard 1) ∈ handleSurface := by
  rw [exterior_handleTube_and_handleSurface_iff, Homeomorph.apply_symm_apply]
  exact ⟨y.1.2, (mem_compl_capDisc_iff _).1 y.2⟩

/-- The part of the holed torus in the exterior of the handle tube is homeomorphic to the torus
of revolution with an open disc removed. -/
def handleSurfaceExteriorHomeomorph :
    ↥(Subtype.val ⁻¹' handleSurface : Set handleTube.exterior) ≃ₜ
      ↥((⋃ _j : Fin 1, capDisc rho '' ball 0 1) ∪
        ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ where
  toFun x := ⟨⟨handleHomeomorph x.1.1,
      ((exterior_handleTube_and_handleSurface_iff _).1 ⟨x.1.2, x.2⟩).1⟩,
    (mem_compl_capDisc_iff _).2 ((exterior_handleTube_and_handleSurface_iff _).1 ⟨x.1.2, x.2⟩).2⟩
  invFun y := ⟨⟨handleHomeomorph.symm y.1.1,
      (symm_mem_exterior_handleTube_and_handleSurface y).1⟩,
    (symm_mem_exterior_handleTube_and_handleSurface y).2⟩
  left_inv _ := Subtype.ext (Subtype.ext (handleHomeomorph.symm_apply_apply _))
  right_inv _ := Subtype.ext (Subtype.ext (handleHomeomorph.apply_symm_apply _))
  continuous_toFun :=
    ((handleHomeomorph.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((handleHomeomorph.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- The part of the holed torus in the exterior of the handle tube is again a surface of genus
one with one boundary circle and no puncture. -/
theorem isOfType_handleSurface_exterior :
    Surface.IsOfType ↥(Subtype.val ⁻¹' handleSurface : Set handleTube.exterior) 1 1 0 :=
  ⟨fun _ => capDisc rho, ∅, fun _ => isOpenEmbedding_capDisc rho_pos.ne',
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨handleSurfaceExteriorHomeomorph⟩⟩

/-- The points on the boundary torus of the part of the holed torus in the exterior of the handle
tube are its boundary points: the points without a neighbourhood homeomorphic to an open subset
of the plane. -/
theorem mem_boundaryTorus_handleTube_iff_not_isPlanarAt
    (x : ↥(Subtype.val ⁻¹' handleSurface : Set handleTube.exterior)) :
    ((x : handleTube.exterior) : EuclideanSpace ℝ (Fin 3)) ∈ handleTube.boundaryTorus 0 ↔
      ¬ Surface.IsPlanarAt x := by
  have hM : ∀ y : Surface.standard 1, Surface.IsPlanarAt y :=
    fun y => Surface.StandardModel.exists_chart 1 y
  rw [← Surface.isPlanarAt_homeomorph_iff handleSurfaceExteriorHomeomorph,
    Surface.not_isPlanarAt_compl_discs_iff (fun _ : Fin 1 => capDisc rho) _ hM
      (fun _ => (isOpenEmbedding_capDisc rho_pos.ne').continuous) (Finset.finite_toSet ∅),
    Set.iUnion_const, capDisc_image_sphere rho_pos, three_mul_rho]
  exact mem_boundaryTorus_handleTube_iff_capParam x.2

end Knot
