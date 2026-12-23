/-
Immersed discs with a given boundary curve in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.FurtherNotions.LinkingNumber.PolarMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Every immersed closed curve in `ℝ³` bounds an immersed disc

The main result is `FurtherNotions.LinkingNumber.exists_immersion`: a smooth closed curve `A` in `ℝ³`
with nowhere vanishing velocity is the boundary of an immersed disc.

The disc is given in polar coordinates. Its core is a family of closed curves that moves along
straight lines from the horizontal unit circle to `A`. After a change of coordinates the velocity of
`A` is nowhere opposite to that of the circle (`exists_ellipse`), so that all these curves are
immersed, and two vector fields `normalOut` and `normalUp` are transverse to all of them. The disc
stays at a small distance from its core and turns around it so fast that its motion is never tangent
to the core. In its inner half it is a surface of revolution that closes up in the middle.
-/

open Complex Metric Set Knot
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkingNumber

/-! ### Cylindrical coordinates -/

/-- The horizontal unit vector with the angle `s`. -/
def radial (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0]

/-- The horizontal unit vector that is a quarter turn ahead of the angle `s`. -/
def tangential (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-Real.sin s, Real.cos s, 0]

/-- The vertical unit vector. -/
def vertical : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The radial vector turns in the tangential direction. -/
theorem hasDerivAt_radial (s : ℝ) : HasDerivAt radial (tangential s) s := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact Real.hasDerivAt_sin s
  · exact hasDerivAt_const s 0

/-- The tangential vector turns against the radial direction. -/
theorem hasDerivAt_tangential (s : ℝ) : HasDerivAt tangential (-radial s) s := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin s).neg
  · exact Real.hasDerivAt_cos s
  · simpa [radial, tangential] using hasDerivAt_const s (0 : ℝ)

/-- The radial vector is smooth in the angle. -/
theorem contDiff_radial {n : WithTop ℕ∞} : ContDiff ℝ n radial := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

/-- The tangential vector is smooth in the angle. -/
theorem contDiff_tangential {n : WithTop ℕ∞} : ContDiff ℝ n tangential := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.neg
  · exact Real.contDiff_cos
  · exact contDiff_const

/-- The radial, tangential and vertical directions are independent. -/
theorem eq_zero_of_frame {s a b d : ℝ}
    (h : a • radial s + b • tangential s + d • vertical = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have h0 : a * Real.cos s + b * -Real.sin s + d * 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : a * Real.sin s + b * Real.cos s + d * 0 = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : a * 0 + b * 0 + d * 1 = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have h3 := Real.sin_sq_add_cos_sq s
  refine ⟨?_, ?_, by linarith⟩
  · linear_combination Real.cos s * h0 + Real.sin s * h1 - a * h3
  · linear_combination Real.cos s * h1 - Real.sin s * h0 - b * h3

/-- The components of a vector in the radial, tangential and vertical directions. -/
theorem eq_frame (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    v = (v 0 * Real.cos s + v 1 * Real.sin s) • radial s +
      (v 1 * Real.cos s - v 0 * Real.sin s) • tangential s + v 2 • vertical := by
  have h3 := Real.sin_sq_add_cos_sq s
  ext i
  fin_cases i
  · show v 0 = (v 0 * Real.cos s + v 1 * Real.sin s) * Real.cos s +
      (v 1 * Real.cos s - v 0 * Real.sin s) * -Real.sin s + v 2 * 0
    linear_combination -v 0 * h3
  · show v 1 = (v 0 * Real.cos s + v 1 * Real.sin s) * Real.sin s +
      (v 1 * Real.cos s - v 0 * Real.sin s) * Real.cos s + v 2 * 0
    linear_combination -v 1 * h3
  · show v 2 = (v 0 * Real.cos s + v 1 * Real.sin s) * 0 +
      (v 1 * Real.cos s - v 0 * Real.sin s) * 0 + v 2 * 1
    ring

/-! ### The profile functions -/

/-- The derivative of the smooth transition vanishes where the function is constant. -/
theorem hasDerivAt_smoothTransition_of_notMem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition 0 x := by
  have hd : DifferentiableAt ℝ Real.smoothTransition x :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)
  have h : deriv Real.smoothTransition x = 0 := by
    rcases le_or_gt x 0 with h0 | h0
    · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.zero_of_nonpos h0]
      exact Real.smoothTransition.nonneg y
    · have h1 : 1 ≤ x := not_lt.1 fun h1 => hx ⟨h0, h1⟩
      refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.one_of_one_le h1]
      exact Real.smoothTransition.le_one y
  rw [← h]
  exact hd.hasDerivAt

/-- The weight of the given curve in the disc: it vanishes in the inner half and is `1` near the
boundary. -/
def weight (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 2)

/-- The distance of the disc from its core, with a sign: `r - 1` near the centre, `d` in the middle,
and decreasing to `0` at the boundary. -/
def width (d r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * r - 1)) * (r - 1) +
    Real.smoothTransition (4 * r - 1) * (d * (1 - Real.smoothTransition (8 * r - 6) * r))

/-- The angle by which the disc has turned around its core. -/
def turn (N r : ℝ) : ℝ := N * (r * Real.smoothTransition (8 * r - 2))

/-- A shifted and scaled smooth transition is smooth. -/
theorem contDiff_smoothTransition_affine (a b : ℝ) :
    ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (a * r - b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The weight is smooth. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight := contDiff_smoothTransition_affine 4 2

/-- The width is smooth. -/
theorem contDiff_width (d : ℝ) : ContDiff ℝ ∞ (width d) := by
  have h1 := contDiff_smoothTransition_affine 4 1
  have h2 := contDiff_smoothTransition_affine 8 6
  exact ((contDiff_const.sub h1).mul (contDiff_id.sub contDiff_const)).add
    (h1.mul (contDiff_const.mul (contDiff_const.sub (h2.mul contDiff_id))))

/-- The angle of the turn is smooth. -/
theorem contDiff_turn (N : ℝ) : ContDiff ℝ ∞ (turn N) :=
  contDiff_const.mul (contDiff_id.mul (contDiff_smoothTransition_affine 8 2))

/-- The derivative of a shifted and scaled smooth transition. -/
theorem hasDerivAt_smoothTransition_affine (a b r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.smoothTransition (a * r - b))
      (deriv Real.smoothTransition (a * r - b) * a) r := by
  have h1 : HasDerivAt (fun r : ℝ => a * r - b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).sub_const b
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (a * r - b))
      (a * r - b) :=
    ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)).hasDerivAt
  exact h2.comp r h1

/-- The derivative of the width. -/
theorem hasDerivAt_width (d r : ℝ) :
    HasDerivAt (width d) (-(deriv Real.smoothTransition (4 * r - 1) * 4) * (r - 1) +
      (1 - Real.smoothTransition (4 * r - 1)) +
      (deriv Real.smoothTransition (4 * r - 1) * 4 *
          (d * (1 - Real.smoothTransition (8 * r - 6) * r)) +
        Real.smoothTransition (4 * r - 1) *
          (d * -(deriv Real.smoothTransition (8 * r - 6) * 8 * r +
            Real.smoothTransition (8 * r - 6))))) r := by
  have h1 := hasDerivAt_smoothTransition_affine 4 1 r
  have h2 := hasDerivAt_smoothTransition_affine 8 6 r
  have h3 : HasDerivAt (width d) _ r := (((h1.const_sub 1).mul ((hasDerivAt_id r).sub_const 1)).add
    (h1.mul (((h2.mul (hasDerivAt_id r)).const_sub 1).const_mul d)))
  exact h3.congr_deriv (by simp only [id, mul_one])

/-- The width increases in the inner half of the disc. -/
theorem deriv_width_pos {d r : ℝ} (hd : 0 < d) (hr : r < 1 / 2) : 0 < deriv (width d) r := by
  have h1 : 0 ≤ deriv Real.smoothTransition (4 * r - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h2 : Real.smoothTransition (4 * r - 1) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have h3 : deriv Real.smoothTransition (8 * r - 6) = 0 :=
    (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.1]).deriv
  rw [(hasDerivAt_width d r).deriv, Real.smoothTransition.zero_of_nonpos (x := 8 * r - 6)
    (by linarith), h3]
  nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - r), mul_nonneg h1 hd.le]

/-- The width is constant in the middle of the disc. -/
theorem deriv_width_eq_zero {d r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    deriv (width d) r = 0 := by
  have h1 : deriv Real.smoothTransition (4 * r - 1) = 0 :=
    (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.2, hr.1]).deriv
  have h3 : deriv Real.smoothTransition (8 * r - 6) = 0 :=
    (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.1, hr.2]).deriv
  rw [(hasDerivAt_width d r).deriv, Real.smoothTransition.zero_of_nonpos (x := 8 * r - 6)
    (by linarith [hr.2]), Real.smoothTransition.one_of_one_le (x := 4 * r - 1)
    (by linarith [hr.1]), h1, h3]
  ring

/-- The width decreases near the boundary of the disc. -/
theorem deriv_width_neg {d r : ℝ} (hd : 0 < d) (hr : 3 / 4 < r) : deriv (width d) r < 0 := by
  have h1 : deriv Real.smoothTransition (4 * r - 1) = 0 :=
    (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.2]).deriv
  have h2 : 0 ≤ deriv Real.smoothTransition (8 * r - 6) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h3 : 0 < Real.smoothTransition (8 * r - 6) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  rw [(hasDerivAt_width d r).deriv, Real.smoothTransition.one_of_one_le (x := 4 * r - 1)
    (by linarith), h1]
  have h4 : 0 < deriv Real.smoothTransition (8 * r - 6) * 8 * r +
      Real.smoothTransition (8 * r - 6) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) h3
  nlinarith [mul_pos hd h4]

/-- The width of the disc is less than `1` in absolute value off the centre. -/
theorem abs_width_lt {d r : ℝ} (hd : 0 < d) (hd1 : d < 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    |width d r| < 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * r - 1)
  have h2 := Real.smoothTransition.le_one (4 * r - 1)
  have h3 := Real.smoothTransition.nonneg (8 * r - 6)
  have h4 := Real.smoothTransition.le_one (8 * r - 6)
  have h5 : 0 ≤ Real.smoothTransition (8 * r - 6) * r := mul_nonneg h3 hr.le
  have h6 : Real.smoothTransition (8 * r - 6) * r ≤ 1 := mul_le_one₀ h4 hr.le hr1
  have h7 : 0 ≤ d * (1 - Real.smoothTransition (8 * r - 6) * r) :=
    mul_nonneg hd.le (sub_nonneg.2 h6)
  have h8 : d * (1 - Real.smoothTransition (8 * r - 6) * r) < 1 := by nlinarith
  rw [abs_lt, width]
  constructor
  · nlinarith [mul_nonneg h1 h7]
  · nlinarith [mul_nonneg h1 h7, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr1)]

/-! ### The disc in polar coordinates -/

variable (A : ℝ → EuclideanSpace ℝ (Fin 3))

/-- The radial component of the velocity of a curve at the angle given by its parameter. -/
def outPart (s : ℝ) : ℝ := deriv A s 0 * Real.cos s + deriv A s 1 * Real.sin s

/-- The vertical component of the velocity of a curve. -/
def upPart (s : ℝ) : ℝ := deriv A s 2

/-- The first of two vector fields that are transverse to the curves between `radial` and `A`. -/
def normalOut (g m s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  radial s - (g * m * outPart A s) • tangential s

/-- The second of two vector fields that are transverse to the curves between `radial` and `A`. -/
def normalUp (g m s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vertical - (g * m * upPart A s) • tangential s

/-- The disc in polar coordinates: its core moves along straight lines from the unit circle in the
inner half to the curve `A` at the boundary, and the disc winds around the core. -/
def discMap (g d N : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  weight p.1 • A p.2 + (1 - weight p.1) • radial p.2 +
    width d p.1 • (Real.cos (turn N p.1) • normalOut A g (weight p.1) p.2 +
      Real.sin (turn N p.1) • normalUp A g (weight p.1) p.2)

/-- The velocity of the disc along a circle, for given values of the profile functions. -/
def circleVelocity (g m d s c c' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  m • deriv A s + (1 - m) • tangential s +
    d • (c • (tangential s - ((g * m * deriv (outPart A) s) • tangential s -
        (g * m * outPart A s) • radial s)) -
      c' • ((g * m * deriv (upPart A) s) • tangential s - (g * m * upPart A s) • radial s))

/-- The velocity of the core of the disc and its normal fields along a ray. -/
def coreVelocity (g d s c c' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  A s - radial s - (d * (g * (c * outPart A s + c' * upPart A s))) • tangential s

variable {A}

/-- The radial component of the velocity of a smooth curve is smooth. -/
theorem contDiff_outPart (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (outPart A) := by
  have h := (contDiff_infty_iff_deriv.1 hA).2
  rw [contDiff_euclidean] at h
  exact ((h 0).mul Real.contDiff_cos).add ((h 1).mul Real.contDiff_sin)

/-- The vertical component of the velocity of a smooth curve is smooth. -/
theorem contDiff_upPart (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (upPart A) := by
  have h := (contDiff_infty_iff_deriv.1 hA).2
  rw [contDiff_euclidean] at h
  exact h 2

/-- The disc is smooth in polar coordinates. -/
theorem contDiff_discMap (hA : ContDiff ℝ ∞ A) (g d N : ℝ) : ContDiff ℝ ∞ (discMap A g d N) := by
  have h1 := contDiff_weight.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := (contDiff_width d).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h3 := (contDiff_turn N).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h4 := (contDiff_radial (n := ∞)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h5 := (contDiff_tangential (n := ∞)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h6 := (contDiff_outPart hA).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h7 := (contDiff_upPart hA).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h8 := hA.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact ((h1.smul h8).add ((contDiff_const.sub h1).smul h4)).add (h2.smul
    (((Real.contDiff_cos.comp h3).smul (h4.sub (((contDiff_const.mul h1).mul h6).smul h5))).add
    ((Real.contDiff_sin.comp h3).smul
      (contDiff_const.sub (((contDiff_const.mul h1).mul h7).smul h5)))))

/-- The partial derivative of the disc along a circle. -/
theorem hasDerivAt_discMap_right (hA : ContDiff ℝ ∞ A) (g d N r s : ℝ) :
    HasDerivAt (fun s => discMap A g d N (r, s)) (circleVelocity A g (weight r) (width d r) s
      (Real.cos (turn N r)) (Real.sin (turn N r))) s := by
  have h1 : HasDerivAt A (deriv A s) s :=
    ((hA.differentiable (by simp)) s).hasDerivAt
  have h2 : HasDerivAt (outPart A) (deriv (outPart A) s) s :=
    (((contDiff_outPart hA).differentiable (by simp)) s).hasDerivAt
  have h3 : HasDerivAt (upPart A) (deriv (upPart A) s) s :=
    (((contDiff_upPart hA).differentiable (by simp)) s).hasDerivAt
  have h4 := hasDerivAt_radial s
  have h5 := hasDerivAt_tangential s
  have h6 : HasDerivAt (fun s => discMap A g d N (r, s)) _ s :=
    ((h1.const_smul (weight r)).add (h4.const_smul (1 - weight r))).add
    ((((h4.sub ((h2.const_mul (g * weight r)).smul h5)).const_smul (Real.cos (turn N r))).add
      (((hasDerivAt_const s vertical).sub ((h3.const_mul (g * weight r)).smul h5)).const_smul
        (Real.sin (turn N r)))).const_smul (width d r))
  refine h6.congr_deriv ?_
  rw [circleVelocity]
  module

/-- The partial derivative of the disc along a ray. -/
theorem hasDerivAt_discMap_left (g d N r s : ℝ) {w' t' : ℝ} (hw : HasDerivAt weight w' r)
    (ht : HasDerivAt (turn N) t' r) :
    HasDerivAt (fun r => discMap A g d N (r, s))
      (w' • coreVelocity A g (width d r) s (Real.cos (turn N r)) (Real.sin (turn N r)) +
      ((deriv (width d) r * Real.cos (turn N r) - width d r * t' * Real.sin (turn N r)) •
        normalOut A g (weight r) s +
      (deriv (width d) r * Real.sin (turn N r) + width d r * t' * Real.cos (turn N r)) •
        normalUp A g (weight r) s)) r := by
  have h1 : HasDerivAt (width d) (deriv (width d) r) r :=
    (((contDiff_width d).differentiable (by simp)) r).hasDerivAt
  have h2 : HasDerivAt (fun r => Real.cos (turn N r)) (-Real.sin (turn N r) * t') r := ht.cos
  have h3 : HasDerivAt (fun r => Real.sin (turn N r)) (Real.cos (turn N r) * t') r := ht.sin
  have h4 : HasDerivAt (fun r => normalOut A g (weight r) s)
      (0 - (g * w' * outPart A s) • tangential s) r :=
    (hasDerivAt_const r (radial s)).sub (((hw.const_mul g).mul_const _).smul_const _)
  have h5 : HasDerivAt (fun r => normalUp A g (weight r) s)
      (0 - (g * w' * upPart A s) • tangential s) r :=
    (hasDerivAt_const r vertical).sub (((hw.const_mul g).mul_const _).smul_const _)
  have h6 : HasDerivAt (fun r => discMap A g d N (r, s)) _ r :=
    ((hw.smul_const (A s)).add ((hw.const_sub 1).smul_const (radial s))).add
      (h1.smul ((h2.smul h4).add (h3.smul h5)))
  refine h6.congr_deriv ?_
  rw [coreVelocity]
  simp only [normalOut, normalUp]
  module

/-! ### Transversality -/

/-- If the velocity of `A` is nowhere opposite to that of the unit circle, the two normal fields can
be chosen transverse to all curves between the circle and `A`. -/
theorem exists_normal_fields (hA : ContDiff ℝ ∞ A)
    (hdir : ∀ s, ∀ k ≥ (0 : ℝ), deriv A s + k • tangential s ≠ 0) :
    ∃ g : ℝ, ∀ m ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-Real.pi) Real.pi,
      0 < g * (m ^ 2 * (outPart A s ^ 2 + upPart A s ^ 2)) +
        (m * (deriv A s 1 * Real.cos s - deriv A s 0 * Real.sin s) + (1 - m)) := by
  have hA' := (contDiff_infty_iff_deriv.1 hA).2
  rw [contDiff_euclidean] at hA'
  have hx := (contDiff_outPart hA).continuous
  have hz := (contDiff_upPart hA).continuous
  have h0 := (hA' 0).continuous
  have h1 := (hA' 1).continuous
  set Q : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * (outPart A p.2 ^ 2 + upPart A p.2 ^ 2) with hQ
  set T : ℝ × ℝ → ℝ := fun p =>
    p.1 * (deriv A p.2 1 * Real.cos p.2 - deriv A p.2 0 * Real.sin p.2) + (1 - p.1) with hT
  have hQc : Continuous Q := (continuous_fst.pow 2).mul
    (((hx.comp continuous_snd).pow 2).add ((hz.comp continuous_snd).pow 2))
  have hTc : Continuous T := (continuous_fst.mul
    (((h1.comp continuous_snd).mul (Real.continuous_cos.comp continuous_snd)).sub
      ((h0.comp continuous_snd).mul (Real.continuous_sin.comp continuous_snd)))).add
    (continuous_const.sub continuous_fst)
  have hQ0 : ∀ p, 0 ≤ Q p := fun p =>
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨n, hn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)) |>.elim_directed_cover
    (fun n : ℕ => {p | 0 < n * Q p + T p})
    (fun n => isOpen_lt continuous_const ((continuous_const.mul hQc).add hTc))
    (fun p hp => by
      rcases (hQ0 p).eq_or_lt with h | h
      · refine mem_iUnion.2 ⟨0, ?_⟩
        show 0 < ((0 : ℕ) : ℝ) * Q p + T p
        rw [Nat.cast_zero, zero_mul, zero_add]
        rcases eq_or_ne p.1 0 with hm | hm
        · show 0 < p.1 * _ + (1 - p.1)
          rw [hm]
          norm_num
        have h2 : outPart A p.2 ^ 2 + upPart A p.2 ^ 2 = 0 :=
          (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 2 hm)
        have hx0 : outPart A p.2 = 0 := by
          nlinarith [sq_nonneg (outPart A p.2), sq_nonneg (upPart A p.2)]
        have hz0 : upPart A p.2 = 0 := by
          nlinarith [sq_nonneg (outPart A p.2), sq_nonneg (upPart A p.2)]
        have hv := eq_frame (deriv A p.2) p.2
        rw [outPart] at hx0
        rw [upPart] at hz0
        rw [hx0, hz0, zero_smul, zero_smul, zero_add, add_zero] at hv
        have hy : 0 < deriv A p.2 1 * Real.cos p.2 - deriv A p.2 0 * Real.sin p.2 := by
          by_contra hneg
          refine hdir p.2 (-(deriv A p.2 1 * Real.cos p.2 - deriv A p.2 0 * Real.sin p.2))
            (by linarith) ?_
          rw [neg_smul, ← hv, add_neg_cancel]
        have hp1 : 0 < p.1 := lt_of_le_of_ne hp.1.1 hm.symm
        exact add_pos_of_pos_of_nonneg (mul_pos hp1 hy) (sub_nonneg.2 hp.1.2)
      · obtain ⟨n, hn⟩ := exists_nat_gt (-T p / Q p)
        rw [div_lt_iff₀ h] at hn
        exact mem_iUnion.2 ⟨n, by show 0 < n * Q p + T p; linarith⟩)
    (directed_of_isDirected_le fun m n hmn p hp => by
      have h2 : (m : ℝ) * Q p ≤ n * Q p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (hQ0 p)
      have hp' : 0 < (m : ℝ) * Q p + T p := hp
      show 0 < (n : ℝ) * Q p + T p
      linarith)
  exact ⟨n, fun m hm s hs => hn (mk_mem_prod hm hs)⟩

/-- The normal fields are transverse to the curves between the unit circle and `A`. -/
theorem linearIndependent_normal_core {g m s : ℝ} {w : ℂ} (hw : ‖w‖ = 1)
    (h : 0 < g * (m ^ 2 * (outPart A s ^ 2 + upPart A s ^ 2)) +
      (m * (deriv A s 1 * Real.cos s - deriv A s 0 * Real.sin s) + (1 - m))) :
    LinearIndependent ℝ ![w.re • normalOut A g m s + w.im • normalUp A g m s,
      m • deriv A s + (1 - m) • tangential s] := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, normSq_apply] at this
    linarith
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hv := eq_frame (deriv A s) s
  change deriv A s = outPart A s • radial s +
    (deriv A s 1 * Real.cos s - deriv A s 0 * Real.sin s) • tangential s +
      upPart A s • vertical at hv
  set y := deriv A s 1 * Real.cos s - deriv A s 0 * Real.sin s
  rw [hv, normalOut, normalUp] at hab
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_frame (s := s) (a := a * w.re + b * (m * outPart A s))
    (b := -(a * (g * m * (w.re * outPart A s + w.im * upPart A s))) + b * (m * y + (1 - m)))
    (d := a * w.im + b * (m * upPart A s)) (by rw [← hab]; module)
  have hb : b * (g * (m ^ 2 * (outPart A s ^ 2 + upPart A s ^ 2)) + (m * y + (1 - m))) = 0 := by
    linear_combination h2 + g * m * outPart A s * h1 + g * m * upPart A s * h3
  have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right h.ne'
  subst hb0
  refine ⟨?_, rfl⟩
  linear_combination w.re * h1 + w.im * h3 - a * hw2

variable (A) in
/-- The velocities of the disc along a ray, up to a positive factor, and along a circle. The
parameters are the width and the relative speed of the core, the weight, the angle, and the
directions of the motion and of the displacement in the plane of the two normal fields. -/
def velocities (g : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ) : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![p.2.2.2.1.re • normalOut A g p.2.1 p.2.2.1 + p.2.2.2.1.im • normalUp A g p.2.1 p.2.2.1 +
    p.1.2 • coreVelocity A g p.1.1 p.2.2.1 p.2.2.2.2.re p.2.2.2.2.im,
    circleVelocity A g p.2.1 p.1.1 p.2.2.1 p.2.2.2.2.re p.2.2.2.2.im]

/-- The velocities of the disc depend continuously on all parameters. -/
theorem continuous_velocities (hA : ContDiff ℝ ∞ A) (g : ℝ) : Continuous (velocities A g) := by
  have hs : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.2.2.1 := by fun_prop
  have hd : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.1.1 := by fun_prop
  have he : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.1.2 := by fun_prop
  have hm : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.2.1 := by fun_prop
  have hw : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.2.2.2.1 := by fun_prop
  have hv : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ × ℂ × ℂ => p.2.2.2.2 := by fun_prop
  have hw1 := continuous_re.comp hw
  have hw2 := continuous_im.comp hw
  have hv1 := continuous_re.comp hv
  have hv2 := continuous_im.comp hv
  have hx := (contDiff_outPart hA).continuous.comp hs
  have hz := (contDiff_upPart hA).continuous.comp hs
  have hx' := (contDiff_infty_iff_deriv.1 (contDiff_outPart hA)).2.continuous.comp hs
  have hz' := (contDiff_infty_iff_deriv.1 (contDiff_upPart hA)).2.continuous.comp hs
  have hA0 := hA.continuous.comp hs
  have hA1 := (contDiff_infty_iff_deriv.1 hA).2.continuous.comp hs
  have hr := (contDiff_radial (n := 0)).continuous.comp hs
  have ht := (contDiff_tangential (n := 0)).continuous.comp hs
  have hgm := (continuous_const (y := g)).mul hm
  have hout := hr.sub ((hgm.mul hx).smul ht)
  have hup := (continuous_const (y := vertical)).sub ((hgm.mul hz).smul ht)
  have hcore := (hA0.sub hr).sub
    ((hd.mul ((continuous_const (y := g)).mul ((hv1.mul hx).add (hv2.mul hz)))).smul ht)
  have hcirc := ((hm.smul hA1).add (((continuous_const (y := (1 : ℝ))).sub hm).smul ht)).add
    (hd.smul ((hv1.smul (ht.sub (((hgm.mul hx').smul ht).sub ((hgm.mul hx).smul hr)))).sub
      (hv2.smul (((hgm.mul hz').smul ht).sub ((hgm.mul hz).smul hr)))))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((hw1.smul hout).add (hw2.smul hup)).add (he.smul hcore)
  · exact hcirc

/-- For small widths the disc is an immersion, as long as it turns fast enough around its core. -/
theorem exists_linearIndependent (hA : ContDiff ℝ ∞ A)
    (hdir : ∀ s, ∀ k ≥ (0 : ℝ), deriv A s + k • tangential s ≠ 0) :
    ∃ g : ℝ, ∃ δ > 0, ∀ d η : ℝ, |d| < δ → |η| < δ → ∀ m ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ w v : ℂ, ‖w‖ = 1 → ‖v‖ = 1 →
        LinearIndependent ℝ (velocities A g ((d, η), m, s, w, v)) := by
  obtain ⟨g, hg⟩ := exists_normal_fields hA hdir
  have hK : IsCompact ((Icc 0 1 ×ˢ Icc (-Real.pi) Real.pi ×ˢ sphere 0 1 ×ˢ sphere 0 1 :
      Set (ℝ × ℝ × ℂ × ℂ))) := isCompact_Icc.prod
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _)))
  have hopen : IsOpen (velocities A g ⁻¹' {f | LinearIndependent ℝ f}) :=
    isOpen_setOfPred_linearIndependent.preimage (continuous_velocities hA g)
  obtain ⟨U, V, hU, -, h0U, hKV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) hK hopen (by
      rintro ⟨q, m, s, w, v⟩ ⟨hq, hm, hs, hw, hv⟩
      obtain rfl : q = (0, 0) := hq
      have := linearIndependent_normal_core (A := A) (mem_sphere_zero_iff_norm.1 hw) (hg m hm s hs)
      show LinearIndependent ℝ (velocities A g ((0, 0), m, s, w, v))
      simpa only [velocities, circleVelocity, zero_smul, add_zero] using this)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU (0, 0) (h0U rfl)
  refine ⟨g, δ, hδ, fun d η hd hη m hm s hs w v hw hv => ?_⟩
  have h1 : ((d, η), m, s, w, v) ∈ U ×ˢ V := by
    refine ⟨hδU ?_, hKV ⟨hm, hs, mem_sphere_zero_iff_norm.2 hw, mem_sphere_zero_iff_norm.2 hv⟩⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨hd, hη⟩
  exact hUV h1

/-! ### The immersed disc -/

/-- The disc in polar coordinates has period `2π` in the angle. -/
theorem discMap_add_two_pi (hpA : Function.Periodic A (2 * Real.pi)) (g d N r s : ℝ) :
    discMap A g d N (r, s + 2 * Real.pi) = discMap A g d N (r, s) := by
  have h1 : deriv A (s + 2 * Real.pi) = deriv A s := by
    rw [← deriv_comp_add_const, funext hpA]
  simp only [discMap, normalOut, normalUp, outPart, upPart, radial, tangential, h1, hpA s,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The horizontal plane in `ℝ³`. -/
def planeMap : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  reCLM.smulRight !₂[1, 0, 0] + imCLM.smulRight !₂[0, 1, 0]

/-- The horizontal plane in coordinates. -/
theorem planeMap_apply (z : ℂ) : planeMap z = !₂[z.re, z.im, 0] := by
  ext i
  fin_cases i <;> simp [planeMap]

/-- The horizontal plane is embedded. -/
theorem injective_planeMap : Function.Injective planeMap := by
  intro z w h
  rw [planeMap_apply, planeMap_apply] at h
  exact Complex.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)

/-- Near its centre the disc is flat. -/
theorem polarMap_discMap_of_norm_le {g d N : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    polarMap (discMap A g d N) z = planeMap z := by
  have h1 : weight ‖z‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : width d ‖z‖ = ‖z‖ - 1 := by
    rw [width, Real.smoothTransition.zero_of_nonpos (x := 4 * ‖z‖ - 1) (by linarith)]
    ring
  have h3 : turn N ‖z‖ = 0 := by
    rw [turn, Real.smoothTransition.zero_of_nonpos (x := 8 * ‖z‖ - 2) (by linarith)]
    ring
  rw [polarMap, discMap]
  simp only [h1, h2, h3, normalOut, Real.cos_zero, Real.sin_zero, mul_zero, zero_mul, zero_smul,
    sub_zero, one_smul, zero_add, add_zero]
  rw [planeMap_apply]
  ext i
  fin_cases i
  · show Real.cos (arg z) + (‖z‖ - 1) * Real.cos (arg z) = z.re
    linear_combination norm_mul_cos_arg z
  · show Real.sin (arg z) + (‖z‖ - 1) * Real.sin (arg z) = z.im
    linear_combination norm_mul_sin_arg z
  · show (0 : ℝ) + (‖z‖ - 1) * 0 = 0
    ring

/-- The disc is smooth. -/
theorem contDiff_polarMap_discMap (hA : ContDiff ℝ ∞ A) (hpA : Function.Periodic A (2 * Real.pi))
    (g d N : ℝ) : ContDiff ℝ ∞ (polarMap (discMap A g d N)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · refine planeMap.contDiff.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    exact polarMap_discMap_of_norm_le (mem_closedBall_zero_iff.1 hw)
  · exact contDiffAt_polarMap (contDiff_discMap hA g d N) (discMap_add_two_pi hpA g d N) hz

/-- The boundary of the disc is the curve `A`. -/
theorem polarMap_discMap_exp (hpA : Function.Periodic A (2 * Real.pi)) (g d N s : ℝ) :
    polarMap (discMap A g d N) (exp (s * I)) = A s := by
  have h1 : weight 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : width d 1 = 0 := by
    rw [width, Real.smoothTransition.one_of_one_le (x := 8 * 1 - 6) (by norm_num)]
    ring
  have h3 := polarMap_mul_exp (discMap_add_two_pi hpA g d N) one_pos s
  rw [ofReal_one, one_mul] at h3
  rw [h3, discMap]
  simp only [h1, h2, one_smul, sub_self, zero_smul, add_zero]

/-- Scaling one of two independent vectors leaves them independent. -/
theorem linearIndependent_smul_left {x y : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : R ≠ 0)
    (h : LinearIndependent ℝ ![x, y]) : LinearIndependent ℝ ![R • x, y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  obtain ⟨h1, h2⟩ := h (a * R) b (by rw [← hab, smul_smul])
  exact ⟨(mul_eq_zero.1 h1).resolve_right hR, h2⟩

/-- In its inner half the disc is an immersion. -/
theorem linearIndependent_of_lt {d r c c' t' : ℝ} (hc : c ^ 2 + c' ^ 2 = 1) (hd : 0 < d)
    (hd1 : d < 1) (hr : 0 < r) (hr2 : r < 1 / 2) (g s : ℝ) :
    LinearIndependent ℝ ![(deriv (width d) r * c - width d r * t' * c') • normalOut A g 0 s +
      (deriv (width d) r * c' + width d r * t' * c) • normalUp A g 0 s,
      circleVelocity A g 0 (width d r) s c c'] := by
  have h1 := deriv_width_pos hd hr2
  have h2 := abs_lt.1 (abs_width_lt hd hd1 hr (by linarith))
  set e := width d r
  set e' := deriv (width d) r
  have hc1 : |c| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg c']
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [normalOut, normalUp, circleVelocity] at hab
  obtain ⟨h3, h4, h5⟩ := eq_zero_of_frame (s := s) (a := a * (e' * c - e * t' * c'))
    (b := b * (1 + e * c)) (d := a * (e' * c' + e * t' * c)) (by rw [← hab]; module)
  have h6 : 0 < 1 + e * c := by
    have h7 : |e * c| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc1).trans_lt (abs_lt.2 h2)
    linarith [(abs_lt.1 h7).1]
  refine ⟨?_, (mul_eq_zero.1 h4).resolve_right h6.ne'⟩
  have h8 : a * e' = 0 := by linear_combination c * h3 + c' * h5 - a * e' * hc
  exact (mul_eq_zero.1 h8).resolve_right h1.ne'

/-- **Immersed discs with a given boundary.** A smooth closed curve whose velocity is nowhere
opposite to that of the horizontal unit circle is the boundary of an immersed disc. -/
theorem exists_immersion_of_direction (hA : ContDiff ℝ ∞ A)
    (hpA : Function.Periodic A (2 * Real.pi))
    (hdir : ∀ s, ∀ k ≥ (0 : ℝ), deriv A s + k • tangential s ≠ 0) :
    ∃ F : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      (∀ z, ‖z‖ ≤ 1 → Function.Injective (fderiv ℝ F z)) ∧ ∀ s : ℝ, F (exp (s * I)) = A s := by
  obtain ⟨g, δ, hδ, hind⟩ := exists_linearIndependent hA hdir
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (contDiff_infty_iff_deriv.1 contDiff_weight).2.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  set d := min δ 1 / 2 with hd
  have hd0 : 0 < d := half_pos (lt_min hδ one_pos)
  have hdδ : d < δ := (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_left _ _)
  have hd1 : d < 1 := (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_right _ _)
  set N := K / (d * δ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hNK : K / (d * N) < δ := by
    rw [div_lt_iff₀ (mul_pos hd0 hN0)]
    have h1 : K / (d * δ) * (d * δ) = K := div_mul_cancel₀ _ (mul_pos hd0 hδ).ne'
    nlinarith [mul_pos hd0 hδ]
  refine ⟨polarMap (discMap A g d N), contDiff_polarMap_discMap hA hpA g d N, fun z hz => ?_,
    fun s => polarMap_discMap_exp hpA g d N s⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : polarMap (discMap A g d N) =ᶠ[𝓝 0] planeMap := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      exact polarMap_discMap_of_norm_le (mem_closedBall_zero_iff.1 hw)
    rw [h1.fderiv_eq, planeMap.fderiv]
    exact injective_planeMap
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : arg z ∈ Icc (-Real.pi) Real.pi := ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  rw [← norm_mul_exp_arg_mul_I z]
  set r := ‖z‖
  set s := arg z
  have hf : ContDiff ℝ 1 (discMap A g d N) :=
    (contDiff_discMap hA g d N).of_le (by simp)
  have hy := hasDerivAt_discMap_right hA g d N r s
  have hwd : HasDerivAt weight (deriv weight r) r :=
    ((contDiff_weight.differentiable (by simp)) r).hasDerivAt
  have htd : HasDerivAt (turn N) (deriv (turn N) r) r :=
    (((contDiff_turn N).differentiable (by simp)) r).hasDerivAt
  have hcs : Real.cos (turn N r) ^ 2 + Real.sin (turn N r) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rcases lt_or_ge r (1 / 2) with hr2 | hr2
  · -- the inner half
    have hw0 : deriv weight r = 0 := by
      rw [show deriv weight r = _ from (hasDerivAt_smoothTransition_affine 4 2 r).deriv,
        (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.1]).deriv, zero_mul]
    have hwr : weight r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hx := hasDerivAt_discMap_left (A := A) g d N r s hwd htd
    rw [hw0, zero_smul, zero_add, hwr] at hx
    rw [hwr] at hy
    exact injective_fderiv_polarMap hf (discMap_add_two_pi hpA g d N) hr s hx hy
      (linearIndependent_of_lt hcs hd0 hd1 hr hr2 g s)
  · -- the outer half
    have htN : deriv (turn N) r = N := by
      have h1 := ((hasDerivAt_id r).mul (hasDerivAt_smoothTransition_affine 8 2 r)).const_mul N
      have h2 : HasDerivAt (turn N) _ r := h1
      rw [h2.deriv, Real.smoothTransition.one_of_one_le (x := 8 * r - 2) (by linarith),
        (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.2]).deriv]
      simp
    rw [htN] at htd
    have hx := hasDerivAt_discMap_left (A := A) g d N r s hwd htd
    have h8 := Real.smoothTransition.nonneg (8 * r - 6)
    have he : width d r = d * (1 - Real.smoothTransition (8 * r - 6) * r) := by
      rw [width, Real.smoothTransition.one_of_one_le (x := 4 * r - 1) (by linarith)]
      ring
    have hed : |width d r| < δ := by
      have h9 : Real.smoothTransition (8 * r - 6) * r ≤ 1 :=
        mul_le_one₀ (Real.smoothTransition.le_one _) hr.le hz
      rw [he, abs_of_nonneg (mul_nonneg hd0.le (sub_nonneg.2 h9))]
      nlinarith [mul_nonneg hd0.le (mul_nonneg h8 hr.le)]
    -- the speed of the disc in the plane of the normal fields
    set R := Real.sqrt (deriv (width d) r ^ 2 + (width d r * N) ^ 2) with hRdef
    have hR : 0 < R ∧ |deriv weight r / R| < δ := by
      rcases le_or_gt r (3 / 4) with hr3 | hr3
      · have h1 : width d r = d := by
          rw [he, Real.smoothTransition.zero_of_nonpos (by linarith)]
          ring
        have h2 : R = d * N := by
          rw [hRdef, deriv_width_eq_zero ⟨hr2, hr3⟩, h1, zero_pow two_ne_zero, zero_add,
            Real.sqrt_sq (mul_pos hd0 hN0).le]
        rw [h2, abs_div, abs_of_pos (mul_pos hd0 hN0)]
        refine ⟨mul_pos hd0 hN0, lt_of_le_of_lt ?_ hNK⟩
        exact div_le_div_of_nonneg_right (hK r ⟨hr.le, hz⟩) (mul_pos hd0 hN0).le
      · have h1 := deriv_width_neg hd0 hr3
        have h2 : deriv weight r = 0 := by
          rw [show deriv weight r = _ from (hasDerivAt_smoothTransition_affine 4 2 r).deriv,
            (hasDerivAt_smoothTransition_of_notMem fun h => by linarith [h.2]).deriv, zero_mul]
        rw [h2, zero_div, abs_zero]
        exact ⟨Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_neg h1) (sq_nonneg _)), hδ⟩
    have hR2 : R ^ 2 = deriv (width d) r ^ 2 + (width d r * N) ^ 2 := Real.sq_sqrt (by positivity)
    have hR0 := hR.1.ne'
    set c := Real.cos (turn N r)
    set c' := Real.sin (turn N r)
    set p := deriv (width d) r * c - width d r * N * c' with hp
    set q := deriv (width d) r * c' + width d r * N * c with hq
    have hpq : p ^ 2 + q ^ 2 = R ^ 2 := by
      rw [hR2, hp, hq]
      linear_combination (deriv (width d) r ^ 2 + (width d r * N) ^ 2) * hcs
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖(⟨a, b⟩ : ℂ)‖ = 1 := fun a b h => by
      rw [Complex.norm_def, normSq_mk, Real.sqrt_eq_one]
      linarith
    have key := linearIndependent_smul_left hR0 (hind (width d r) (deriv weight r / R) hed hR.2
      (weight r) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ s hs
      ⟨p / R, q / R⟩ ⟨c, c'⟩ (hnorm _ _ (by field_simp; exact hpq)) (hnorm _ _ hcs))
    have hxe : deriv weight r • coreVelocity A g (width d r) s c c' +
        (p • normalOut A g (weight r) s + q • normalUp A g (weight r) s) =
        R • ((p / R) • normalOut A g (weight r) s + (q / R) • normalUp A g (weight r) s +
          (deriv weight r / R) • coreVelocity A g (width d r) s c c') := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hR0]
      abel
    rw [hxe] at hx
    exact injective_fderiv_polarMap hf (discMap_add_two_pi hpA g d N) hr s hx hy key

/-! ### General curves -/

/-- The velocity of an immersed closed curve is nowhere opposite to the velocity of a suitable
ellipse. -/
theorem exists_ellipse (hA : ContDiff ℝ ∞ A) (himm : ∀ s, deriv A s ≠ 0) :
    ∃ p q : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![p, q] ∧
      ∀ s, ∀ k ≥ (0 : ℝ), deriv A s + k • (Real.cos s • q - Real.sin s • p) ≠ 0 := by
  let Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun x =>
    (Real.cos x.1 • x.2.2 + (x.2.1 * Real.sin x.1) • deriv A x.1,
      Real.sin x.1 • x.2.2 - (x.2.1 * Real.cos x.1) • deriv A x.1)
  have hΦ : ContDiff ℝ 1 Φ := by
    have h1 : ContDiff ℝ 1 (deriv A) := (contDiff_infty_iff_deriv.1 hA).2.of_le (by simp)
    have h2 := h1.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × EuclideanSpace ℝ (Fin 3)))
    have h3 := Real.contDiff_cos (n := 1) |>.comp
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × EuclideanSpace ℝ (Fin 3)))
    have h4 := Real.contDiff_sin (n := 1) |>.comp
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × EuclideanSpace ℝ (Fin 3)))
    have h5 : ContDiff ℝ 1 fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => x.2.1 :=
      contDiff_fst.comp contDiff_snd
    have h6 : ContDiff ℝ 1 fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => x.2.2 :=
      contDiff_snd.comp contDiff_snd
    exact ((h3.smul h6).add ((h5.mul h4).smul h2)).prodMk ((h4.smul h6).sub ((h5.mul h3).smul h2))
  have hdense : Dense (range Φ)ᶜ := hΦ.dense_compl_range_of_finrank_lt_finrank (by simp)
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      LinearIndependent ℝ ![x.1, x.2]} := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ![x.1, x.2] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact isOpen_setOfPred_linearIndependent.preimage hc
  obtain ⟨⟨p, q⟩, hpq, hΦpq⟩ := hdense.inter_open_nonempty _ hopen ⟨(radial 0, tangential 0), by
    rw [mem_ofPred_eq, LinearIndependent.pair_iff]
    intro a b hab
    obtain ⟨h1, h2, -⟩ := eq_zero_of_frame (s := 0) (a := a) (b := b) (d := 0) (by simpa using hab)
    exact ⟨h1, h2⟩⟩
  refine ⟨p, q, hpq, fun s k hk h => ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · rw [zero_smul, add_zero] at h
    exact himm s h
  · refine hΦpq ⟨(s, k⁻¹, Real.cos s • p + Real.sin s • q), ?_⟩
    have h1 : deriv A s = -(k • (Real.cos s • q - Real.sin s • p)) := eq_neg_of_add_eq_zero_left h
    have h2 := Real.sin_sq_add_cos_sq s
    have h3 : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
    simp only [Φ, h1]
    refine Prod.ext ?_ ?_
    · linear_combination (norm := module) h2 • p +
        h3 • (Real.sin s ^ 2 • p - (Real.sin s * Real.cos s) • q)
    · linear_combination (norm := module) h2 • q +
        h3 • (Real.cos s ^ 2 • q - (Real.sin s * Real.cos s) • p)

/-- Two independent vectors of `ℝ³` are the first two basis vectors in suitable coordinates. -/
theorem exists_equiv_of_linearIndependent {p q : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![p, q]) :
    ∃ g : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      g p = !₂[1, 0, 0] ∧ g q = !₂[0, 1, 0] := by
  obtain ⟨n, hn⟩ : ∃ n, n ∉ Submodule.span ℝ (range ![p, q]) := by
    by_contra! hall
    have h1 := finrank_span_eq_card h
    rw [(Submodule.eq_top_iff').2 hall, finrank_top] at h1
    simp at h1
  have h1 : LinearIndependent ℝ (Fin.snoc ![p, q] n : Fin 3 → EuclideanSpace ℝ (Fin 3)) :=
    linearIndependent_finSnoc.2 ⟨h, hn⟩
  let b := basisOfLinearIndependentOfCardEqFinrank h1 (by simp)
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb : ∀ i, b i = (Fin.snoc ![p, q] n : Fin 3 → EuclideanSpace ℝ (Fin 3)) i := fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨(b.equiv c (Equiv.refl _)).toContinuousLinearEquiv, ?_, ?_⟩
  · have h2 := b.equiv_apply 0 c (Equiv.refl _)
    rw [hb] at h2
    refine h2.trans ?_
    ext i
    fin_cases i <;> simp [c]
  · have h2 := b.equiv_apply 1 c (Equiv.refl _)
    rw [hb] at h2
    refine h2.trans ?_
    ext i
    fin_cases i <;> simp [c]

/-- **Immersed discs with a given boundary.** Every smooth immersed closed curve in `ℝ³` is the
boundary of an immersed disc. -/
theorem exists_immersion (hA : ContDiff ℝ ∞ A) (hpA : Function.Periodic A (2 * Real.pi))
    (himm : ∀ s, deriv A s ≠ 0) :
    ∃ F : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      (∀ z, ‖z‖ ≤ 1 → Function.Injective (fderiv ℝ F z)) ∧ ∀ s : ℝ, F (exp (s * I)) = A s := by
  obtain ⟨p, q, hpq, hdir⟩ := exists_ellipse hA himm
  obtain ⟨g, hgp, hgq⟩ := exists_equiv_of_linearIndependent hpq
  have hd : ∀ s, deriv (fun s => g (A s)) s = g (deriv A s) := fun s =>
    (g.hasFDerivAt.comp_hasDerivAt s ((hA.differentiable (by simp)) s).hasDerivAt).deriv
  have ht : ∀ s, tangential s = g (Real.cos s • q - Real.sin s • p) := fun s => by
    rw [map_sub, map_smul, map_smul, hgp, hgq]
    ext i
    fin_cases i <;> simp [tangential]
  obtain ⟨F, hF, hinj, hbd⟩ := exists_immersion_of_direction (A := fun s => g (A s))
    (g.contDiff.comp hA) (fun s => congrArg g (hpA s)) (fun s k hk h => by
      rw [hd, ht, ← map_smul, ← map_add, map_eq_zero_iff g g.injective] at h
      exact hdir s k hk h)
  refine ⟨fun z => g.symm (F z), g.symm.contDiff.comp hF, fun z hz => ?_, fun s => ?_⟩
  · have h1 : fderiv ℝ (fun z => g.symm (F z)) z =
        (g.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (fderiv ℝ F z) :=
      (g.symm.hasFDerivAt.comp z ((hF.differentiable (by simp)) z).hasFDerivAt).fderiv
    rw [h1]
    exact g.symm.injective.comp (hinj z hz)
  · show g.symm (F _) = A s
    rw [hbd, g.symm_apply_apply]

end FurtherNotions.LinkingNumber
