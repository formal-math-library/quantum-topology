/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.Rotation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The quotient of space by the rotations of order `p` about the vertical axis

In the coordinates `(z, h) ∈ ℂ × ℝ` of `ℝ³` the map `(z, h) ↦ (z ^ p, h)` is the quotient by the
rotations of order dividing `p` about the vertical axis.  A shear downstairs along a horizontal
vector lifts, near the points where it moves `z ^ p` by less than its size, to the map
`(z, h) ↦ (z · (1 - h w / z ^ p) ^ (1 / p), h)`.

## Main definitions and results

* `Knot.horiz`, `Knot.ofHoriz`: the horizontal complex coordinate and the point with given
  coordinates.
* `Knot.axisPow`: the map `(z, h) ↦ (z ^ p, h)`.
* `Knot.rootShear`: the lift of the shear along `w`; `Knot.horiz_rootShear_pow`,
  `Knot.rootShear_rotZ`, `Knot.eq_of_horiz_rootShear_eq`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The horizontal coordinate `x + y i` of the point `(x, y, h)`. -/
noncomputable def horiz : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

/-- The point with the horizontal coordinate `z` and the height `h`. -/
noncomputable def ofHoriz : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (EuclideanSpace.single 0 1) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (EuclideanSpace.single 1 1) +
    (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (EuclideanSpace.single 2 1)

/-- The real part of the horizontal coordinate is the first coordinate. -/
@[simp] theorem horiz_re (x : EuclideanSpace ℝ (Fin 3)) : (horiz x).re = x 0 := by simp [horiz]

/-- The imaginary part of the horizontal coordinate is the second coordinate. -/
@[simp] theorem horiz_im (x : EuclideanSpace ℝ (Fin 3)) : (horiz x).im = x 1 := by simp [horiz]

/-- The first coordinate of the point with given coordinates. -/
@[simp] theorem ofHoriz_apply_zero (z : ℂ) (h : ℝ) : ofHoriz (z, h) 0 = z.re := by
  simp [ofHoriz]

/-- The second coordinate of the point with given coordinates. -/
@[simp] theorem ofHoriz_apply_one (z : ℂ) (h : ℝ) : ofHoriz (z, h) 1 = z.im := by
  simp [ofHoriz]

/-- The height of the point with given coordinates. -/
@[simp] theorem ofHoriz_apply_two (z : ℂ) (h : ℝ) : ofHoriz (z, h) 2 = h := by
  simp [ofHoriz]

/-- The horizontal coordinate of the point with given coordinates. -/
@[simp] theorem horiz_ofHoriz (z : ℂ) (h : ℝ) : horiz (ofHoriz (z, h)) = z := by
  apply Complex.ext <;> simp

/-- The two coordinates determine the point. -/
theorem eq_of_horiz_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : horiz x = horiz y)
    (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [horiz_re, horiz_im] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The rotation by `θ` multiplies the horizontal coordinate by `exp (i θ)`. -/
theorem horiz_rotZ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horiz (rotZ θ x) = Complex.exp (θ * Complex.I) * horiz x := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [rotZ_apply_zero, rotZ_apply_one, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]
  ring

/-- The map `(z, h) ↦ (z ^ p, h)`. -/
noncomputable def axisPow (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofHoriz (horiz x ^ p, x 2)

/-- The map raises the horizontal coordinate to the power `p`. -/
theorem horiz_axisPow (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    horiz (axisPow p x) = horiz x ^ p :=
  horiz_ofHoriz _ _

/-- The map keeps the height. -/
theorem axisPow_apply_two (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : axisPow p x 2 = x 2 :=
  ofHoriz_apply_two _ _

/-- The map `(z, h) ↦ (z ^ p, h)` is smooth. -/
theorem contDiff_axisPow (p : ℕ) : ContDiff ℝ ∞ (axisPow p) :=
  ofHoriz.contDiff.comp ((horiz.contDiff.pow p).prodMk
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)

/-- The velocity of the image of a curve under `(z, h) ↦ (z ^ p, h)`. -/
theorem hasDerivAt_axisPow_comp (p : ℕ) {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hc : HasDerivAt c v t) :
    HasDerivAt (fun x => axisPow p (c x))
      (ofHoriz (p * horiz (c t) ^ (p - 1) * horiz v, v 2)) t :=
  ofHoriz.hasFDerivAt.comp_hasDerivAt t
    (((horiz.hasFDerivAt.comp_hasDerivAt t hc).pow p).prodMk
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt t hc))

/-- Off the axis the map `(z, h) ↦ (z ^ p, h)` kills no velocity. -/
theorem ofHoriz_axisPow_deriv_ne_zero {p : ℕ} (hp : p ≠ 0) {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : horiz x ≠ 0) (hv : v ≠ 0) :
    ofHoriz (p * horiz x ^ (p - 1) * horiz v, v 2) ≠ 0 := by
  intro h0
  apply hv
  have h1 := congrArg horiz h0
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h0
  simp only [horiz_ofHoriz, map_zero, mul_eq_zero, Nat.cast_eq_zero, hp, false_or,
    pow_eq_zero_iff', hx, false_and] at h1
  simp only [ofHoriz_apply_two, PiLp.zero_apply] at h2
  exact eq_of_horiz_eq (h1.trans (map_zero horiz).symm) (by simpa using h2)

/-- The factor `(1 - h w / z ^ p) ^ (1 / p)` of the lifted shear. -/
noncomputable def rootFactor (p : ℕ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 - (x 2 : ℂ) * w / horiz x ^ p) ^ (1 / (p : ℂ))

/-- The lift `(z, h) ↦ (z (1 - h w / z ^ p) ^ (1 / p), h)` of the shear along `w`. -/
noncomputable def rootShear (p : ℕ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ofHoriz (horiz x * rootFactor p w x, x 2)

/-- The lifted shear multiplies the horizontal coordinate by the root factor. -/
theorem horiz_rootShear (p : ℕ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    horiz (rootShear p w x) = horiz x * rootFactor p w x :=
  horiz_ofHoriz _ _

/-- The lifted shear keeps the height. -/
theorem rootShear_apply_two (p : ℕ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    rootShear p w x 2 = x 2 :=
  ofHoriz_apply_two _ _

/-- The lifted shear along `0` is the identity. -/
theorem rootShear_zero (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : rootShear p 0 x = x :=
  eq_of_horiz_eq (by simp [horiz_rootShear, rootFactor]) (rootShear_apply_two _ _ _)

/-- The lifted shear lifts the shear: `z ^ p` becomes `z ^ p - h w`. -/
theorem horiz_rootShear_pow {p : ℕ} (hp : p ≠ 0) (w : ℂ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : horiz x ≠ 0) : horiz (rootShear p w x) ^ p = horiz x ^ p - (x 2 : ℂ) * w := by
  rw [horiz_rootShear, mul_pow, rootFactor, one_div, Complex.cpow_nat_inv_pow _ hp, mul_sub,
    mul_one, mul_div_cancel₀ _ (pow_ne_zero _ hx)]

/-- The lifted shear commutes with the rotations of order dividing `p`. -/
theorem rootShear_rotZ {p : ℕ} {θ : ℝ} (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (w : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : rootShear p w (rotZ θ x) = rotZ θ (rootShear p w x) := by
  refine eq_of_horiz_eq ?_ (by simp only [rotZ_apply_two, rootShear_apply_two])
  simp only [horiz_rootShear, horiz_rotZ, rootFactor, rotZ_apply_two, mul_pow, hθ, one_mul]
  ring

/-- The smallness of the shift downstairs that makes the lifted shear a smooth family of
embeddings. -/
theorem one_sub_mem_slitPlane {a : ℂ} (ha : ‖a‖ < 1) : 1 - a ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have := (Complex.abs_re_le_norm a).trans_lt ha
  rw [abs_lt] at this
  simp
  linarith

/-- Off the axis, where the shift is small, the lifted shear stays off the axis. -/
theorem horiz_rootShear_ne_zero {p : ℕ} {w : ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : horiz x ≠ 0) (hw : ‖(x 2 : ℂ) * w / horiz x ^ p‖ < 1) :
    horiz (rootShear p w x) ≠ 0 := by
  rw [horiz_rootShear]
  refine mul_ne_zero hx fun h => ?_
  exact Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
    ((Complex.cpow_eq_zero_iff _ _).1 h).1

/-- Two points off the axis with the same image downstairs have lifted shears with the same
horizontal coordinate only if they are equal. -/
theorem eq_of_horiz_rootShear_eq {p : ℕ} {w : ℂ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : horiz x ≠ 0) (hw : ‖(x 2 : ℂ) * w / horiz x ^ p‖ < 1)
    (hq : axisPow p x = axisPow p y) (h : horiz (rootShear p w x) = horiz (rootShear p w y)) :
    x = y := by
  have h1 := congrArg horiz hq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hq
  simp only [horiz_axisPow, axisPow_apply_two] at h1 h2
  have hne := horiz_rootShear_ne_zero hx hw
  rw [horiz_rootShear] at hne
  have hf : rootFactor p w y = rootFactor p w x := by rw [rootFactor, rootFactor, h1, h2]
  rw [horiz_rootShear, horiz_rootShear, hf] at h
  exact eq_of_horiz_eq (mul_right_cancel₀ (right_ne_zero_of_mul hne) h) h2

/-- Lifted shears of a smoothly moving point by a smoothly moving shift are smooth where the
shift is small. -/
theorem contDiffAt_rootShear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℕ}
    {f : X → ℂ} {g : X → EuclideanSpace ℝ (Fin 3)} {a : X} (hf : ContDiffAt ℝ ∞ f a)
    (hg : ContDiffAt ℝ ∞ g a) (hx : horiz (g a) ≠ 0)
    (hw : ‖(g a 2 : ℂ) * f a / horiz (g a) ^ p‖ < 1) :
    ContDiffAt ℝ ∞ (fun y => rootShear p (f y) (g y)) a := by
  have hh : ContDiffAt ℝ ∞ (fun y => horiz (g y)) a := horiz.contDiff.contDiffAt.comp a hg
  have h2 : ContDiffAt ℝ ∞ (fun y => g y 2) a :=
    (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp a hg
  have hc : ContDiffAt ℂ ∞ (fun z : ℂ => z ^ (1 / (p : ℂ)))
      (1 - (g a 2 : ℂ) * f a / horiz (g a) ^ p) :=
    ((analyticAt_id (𝕜 := ℂ) (z := 1 - (g a 2 : ℂ) * f a / horiz (g a) ^ p)).cpow analyticAt_const
      (one_sub_mem_slitPlane hw)).contDiffAt
  have hbase : ContDiffAt ℝ ∞ (fun y => 1 - (g y 2 : ℂ) * f y / horiz (g y) ^ p) a :=
    contDiffAt_const.sub (((Complex.ofRealCLM.contDiff.contDiffAt.comp a h2).mul hf).mul
      ((hh.pow p).inv (pow_ne_zero _ hx)))
  exact ofHoriz.contDiff.contDiffAt.comp a
    ((hh.mul (ContDiffAt.comp (g := fun z : ℂ => z ^ (1 / (p : ℂ))) a
      (hc.restrict_scalars ℝ) hbase)).prodMk h2)

end Knot
