/-
The clasp knot of the solid torus: a knot that winds zero times around the solid torus, lies in no
ball and is not isotopic to the core.
-/
import Canon.Knot.Ambient
import Canon.Knot.Tame
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Knot.TameOfTube

/-!
# The clasp knot of the solid torus

The solid torus is `S¹ × D²`, the product of the unit circle with the closed unit disc of the
complex plane, and its core is the circle `S¹ × {0}`.  A knot of the solid torus can be essential
without winding around it: the standard example is a thin loop that runs around the solid torus
and whose two ends hook into each other, as in a Whitehead double.  This file gives such a knot
by a formula and proves that it is essential.

The solid torus is covered by `ℝ × D²` through the screw map `Knot.Pattern.screw`,
`(a, w) ↦ (exp a, w · exp (a / 4))`: going once around the circle turns the disc by a quarter
turn.  The clasp knot is the image of the ellipse `{(3π/2 · c, s / 2) : c² + s² = 1}`, which
lies in the real plane of the cover and is three quarters of a turn long on both sides of its
centre.  Its translates by full turns lie in planes that are perpendicular to the neighbouring
ones and hook into each other, so that the lifts of the knot form a chain.

## Main definitions

* `Knot.Pattern.claspCurve`: the clasp knot as a closed curve,
  `z ↦ (exp (3π/2 · Re z), (Im z / 2) · exp (3π/8 · Re z))`;
* `Knot.Pattern.claspTube`: a tube around it, an embedding of the solid torus into itself.

## Main results

* `Knot.Pattern.range_claspCurve_eq_setOf`: the clasp knot as an explicit subset;
* `Knot.Pattern.exists_isTube_range_claspCurve`: the clasp knot is tame;
* `Knot.Pattern.exists_nullhomotopy_claspCurve`: the clasp curve is homotopic to a constant;
* `Knot.Pattern.not_range_claspCurve_subset_range`: it is contained in no embedded ball;
* `Knot.Pattern.not_ambientIsotopic_range_claspCurve_core`: it is not ambient isotopic to the
  core, because it winds zero times around the solid torus
  (`Knot.Pattern.not_ambientIsotopic_core_of_fst_eq_exp`).

The second result lifts the ball to the cover.  The lift that contains the ellipse is disjoint
from its translate by a full turn, which contains the next ellipse; but the next ellipse winds
once around the first one, as the function `(a, w) ↦ (2a / 3π)² + (2 Re w)² - 1 + i Im w`, which
vanishes on the first ellipse only, shows.
-/

open Topology Set Metric Real

namespace Knot.Pattern

/-! ### The screw map -/

/-- The screw map onto the solid torus `S¹ × D²`: the point at angle `a` along the circle whose
disc coordinate is `w` turned by the angle `a / 4`.  Adding `2π` to `a` and turning `w` back by a
quarter turn gives the same point. -/
noncomputable def screw (a : ℝ) (w : closedBall (0 : ℂ) 1) : Circle × closedBall (0 : ℂ) 1 :=
  (Circle.exp a, ⟨(w : ℂ) * Circle.exp (a / 4), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_closedBall_zero_iff.1 w.2⟩)

/-- The screw map is continuous in the angle and the disc coordinate together. -/
theorem continuous_screw {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {w : X → closedBall (0 : ℂ) 1} (ha : Continuous a) (hw : Continuous w) :
    Continuous fun x => screw (a x) (w x) := by
  unfold screw
  refine (Circle.exp.continuous.comp ha).prodMk (Continuous.subtype_mk ?_ _)
  exact (continuous_subtype_val.comp hw).mul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (ha.div_const 4)))

/-- The value of `Circle.exp` at a quarter turn is `i`. -/
theorem coe_exp_pi_div_two : (Circle.exp (π / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- Two points of the screw map agree only if the angles differ by a multiple `m` of `2π` and
the disc coordinates by `m` quarter turns. -/
theorem exists_int_of_screw_eq {a a' : ℝ} {w w' : closedBall (0 : ℂ) 1}
    (h : screw a w = screw a' w') :
    ∃ m : ℤ, a = a' + m * (2 * π) ∧ (w' : ℂ) = (w : ℂ) * (Complex.I) ^ m := by
  have h1 : Circle.exp a = Circle.exp a' := congrArg Prod.fst h
  have h2 : (w : ℂ) * Circle.exp (a / 4) = (w' : ℂ) * Circle.exp (a' / 4) :=
    congrArg (fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ)) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨m, hm, ?_⟩
  have h3 : a / 4 = m * (π / 2) + a' / 4 := by rw [hm]; ring
  rw [h3, Circle.exp_add, Circle.exp_intCast_mul, Circle.coe_mul, Circle.coe_zpow,
    coe_exp_pi_div_two, ← mul_assoc] at h2
  exact (mul_right_cancel₀ (Circle.coe_ne_zero _) h2).symm

/-! ### The clasp tube -/

/-- The coordinates of a point of the unit circle are at most `1` in absolute value, and their
squares add up to `1`. -/
theorem circle_re_im (z : Circle) :
    |(z : ℂ).re| ≤ 1 ∧ |(z : ℂ).im| ≤ 1 ∧ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h1 := Complex.abs_re_le_norm (z : ℂ)
  have h2 := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have h3 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h3
  rw [← h3]
  ring

/-- The coordinates of a point of the closed unit disc are at most `1` in absolute value. -/
theorem closedBall_re_im (u : closedBall (0 : ℂ) 1) : |(u : ℂ).re| ≤ 1 ∧ |(u : ℂ).im| ≤ 1 := by
  have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
  exact ⟨(Complex.abs_re_le_norm _).trans hu, (Complex.abs_im_le_norm _).trans hu⟩

/-- A pair of real numbers whose squares add up to `1` gives a point of the unit circle. -/
theorem exists_circle_re_im {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = c ∧ (z : ℂ).im = s := by
  have hz : (⟨c, s⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  exact ⟨⟨_, hz⟩, rfl, rfl⟩

/-- The tube around the clasp knot: the screw map applied to a tube of radius `1 / 10` around
the ellipse with half-axes `3π / 2` along the angle and `1 / 2` along the real axis of the disc.
The ellipse is longer than a full turn, and its two ends, a quarter turn apart, hook into each
other. -/
noncomputable def claspTube (p : Circle × closedBall (0 : ℂ) 1) : Circle × closedBall (0 : ℂ) 1 :=
  screw (3 * π / 2 * ((1 + (p.2 : ℂ).re / 10) * (p.1 : ℂ).re))
    ⟨(((1 + (p.2 : ℂ).re / 10) * (p.1 : ℂ).im / 2 : ℝ) : ℂ) +
      (((p.2 : ℂ).im / 10 : ℝ) : ℂ) * Complex.I, by
      obtain ⟨-, hs, -⟩ := circle_re_im p.1
      obtain ⟨hu1, hu2⟩ := closedBall_re_im p.2
      rw [abs_le] at hs hu1 hu2
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(1 + (p.2 : ℂ).re / 10) * (p.1 : ℂ).im / 2| ≤ 11 / 20 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h2 : |(p.2 : ℂ).im / 10| ≤ 1 / 10 := by
        rw [abs_le]
        constructor <;> linarith
      linarith⟩

/-- The clasp tube is continuous. -/
theorem continuous_claspTube : Continuous claspTube := by
  unfold claspTube
  have hc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hR : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => 1 + (p.2 : ℂ).re / 10 :=
    continuous_const.add ((Complex.continuous_re.comp hu).div_const 10)
  refine continuous_screw (continuous_const.mul (hR.mul (Complex.continuous_re.comp hc)))
    (Continuous.subtype_mk ?_ _)
  exact (Complex.continuous_ofReal.comp
    ((hR.mul (Complex.continuous_im.comp hc)).div_const 2)).add
      ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp hu).div_const 10)).mul
        continuous_const)

/-- Two points of the tube of radius `1 / 10` around the ellipse, both within `1 / 10` of the
plane of the other axis, cannot differ by a full turn. -/
theorem clasp_aux {R c s R' c' s' : ℝ} (hR : 9 / 10 ≤ R) (hR1 : R ≤ 11 / 10) (hR' : 9 / 10 ≤ R')
    (hR1' : R' ≤ 11 / 10) (hcs : c ^ 2 + s ^ 2 = 1) (hcs' : c' ^ 2 + s' ^ 2 = 1)
    (hx : |R * s / 2| ≤ 1 / 10) (hx' : |R' * s' / 2| ≤ 1 / 10)
    (h : 3 / 4 * (R * c - R' * c') = 1) : False := by
  rw [abs_le] at hx hx'
  have key : ∀ {R c s : ℝ}, 9 / 10 ≤ R → R ≤ 11 / 10 → c ^ 2 + s ^ 2 = 1 →
      -(1 / 10) ≤ R * s / 2 ∧ R * s / 2 ≤ 1 / 10 →
      693 / 1600 ≤ (3 / 4 * (R * c)) ^ 2 ∧ (3 / 4 * (R * c)) ^ 2 ≤ 1089 / 1600 := by
    intro R c s hR hR1 hcs hx
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    have e : (3 / 4 * (R * c)) ^ 2 = 9 / 16 * (R ^ 2 - (R * s) ^ 2) := by
      calc (3 / 4 * (R * c)) ^ 2 = 9 / 16 * (R ^ 2 * c ^ 2) := by ring
        _ = 9 / 16 * (R ^ 2 * (1 - s ^ 2)) := by rw [hc]
        _ = 9 / 16 * (R ^ 2 - (R * s) ^ 2) := by ring
    have h1 : (R * s) ^ 2 ≤ 4 / 100 := by nlinarith
    have h2 : 81 / 100 ≤ R ^ 2 := by nlinarith
    have h3 : R ^ 2 ≤ 121 / 100 := by nlinarith
    rw [e]
    constructor
    · linarith
    · nlinarith [sq_nonneg (R * s)]
  obtain ⟨h2, h3⟩ := key hR hR1 hcs hx
  obtain ⟨h2', h3'⟩ := key hR' hR1' hcs' hx'
  set t := 3 / 4 * (R * c) with ht
  set t' := 3 / 4 * (R' * c') with ht'
  have h4 : t = t' + 1 := by rw [ht, ht']; linarith
  have h5 : -(499 / 800) ≤ t' := by nlinarith
  have h6 : t' ≤ -(301 / 800) := by nlinarith
  nlinarith

/-- The clasp tube is injective. -/
theorem injective_claspTube : Function.Injective claspTube := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ h
  obtain ⟨m, hm, hw⟩ := exists_int_of_screw_eq h
  obtain ⟨hc1, hs1, hcs⟩ := circle_re_im z
  obtain ⟨hc1', hs1', hcs'⟩ := circle_re_im z'
  obtain ⟨hu1, hu2⟩ := closedBall_re_im u
  obtain ⟨hu1', hu2'⟩ := closedBall_re_im u'
  rw [abs_le] at hc1 hc1' hu1 hu1' hu2 hu2'
  simp only at hm hw
  have hR : 9 / 10 ≤ 1 + (u : ℂ).re / 10 := by linarith
  have hR1 : 1 + (u : ℂ).re / 10 ≤ 11 / 10 := by linarith
  have hR' : 9 / 10 ≤ 1 + (u' : ℂ).re / 10 := by linarith
  have hR1' : 1 + (u' : ℂ).re / 10 ≤ 11 / 10 := by linarith
  have hy : |(u : ℂ).im / 10| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith
  have hy' : |(u' : ℂ).im / 10| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith
  have hm' : (m : ℝ) = 3 / 4 * ((1 + (u : ℂ).re / 10) * (z : ℂ).re -
      (1 + (u' : ℂ).re / 10) * (z' : ℂ).re) := by
    have hpi : π ≠ 0 := pi_ne_zero
    have h1 : (m : ℝ) * (2 * π) = 3 / 4 * ((1 + (u : ℂ).re / 10) * (z : ℂ).re -
        (1 + (u' : ℂ).re / 10) * (z' : ℂ).re) * (2 * π) := by linarith
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hpi) h1
  have hm1 : m = 0 ∨ m = 1 ∨ m = -1 := by
    have h1 : (m : ℝ) < 2 := by rw [hm']; nlinarith
    have h2 : (-2 : ℝ) < m := by rw [hm']; nlinarith
    have h1' : m < 2 := by exact_mod_cast h1
    have h2' : -2 < m := by exact_mod_cast h2
    omega
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  rcases hm1 with rfl | rfl | rfl
  · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.ofReal_im,
      zero_div, add_zero, mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, sub_self,
      zpow_ofNat, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj',
      Complex.mul_im, zero_mul, zero_add, Int.cast_zero, zero_eq_mul, div_eq_zero_iff, or_self,
      false_or] at hre him hm'
    have hRR : (1 + (u : ℂ).re / 10) ^ 2 = (1 + (u' : ℂ).re / 10) ^ 2 := by
      have e1 : (1 + (u : ℂ).re / 10) ^ 2 = ((1 + (u : ℂ).re / 10) * (z : ℂ).re) ^ 2 +
          ((1 + (u : ℂ).re / 10) * (z : ℂ).im) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, hcs, mul_one]
      have e2 : (1 + (u' : ℂ).re / 10) ^ 2 = ((1 + (u' : ℂ).re / 10) * (z' : ℂ).re) ^ 2 +
          ((1 + (u' : ℂ).re / 10) * (z' : ℂ).im) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, hcs', mul_one]
      rw [e1, e2, hre, sub_eq_zero.1 hm']
    have hRe : 1 + (u : ℂ).re / 10 = 1 + (u' : ℂ).re / 10 := by
      nlinarith
    have hRpos : (1 + (u' : ℂ).re / 10) ≠ 0 := by linarith
    have hc : (z : ℂ).re = (z' : ℂ).re := by
      rw [hRe] at hm'
      exact mul_left_cancel₀ hRpos (sub_eq_zero.1 hm')
    have hs : (z : ℂ).im = (z' : ℂ).im := by
      rw [hRe] at hre
      exact (mul_left_cancel₀ hRpos hre).symm
    exact Prod.ext (Circle.ext (Complex.ext hc hs))
      (Subtype.ext (Complex.ext (by linarith) him.symm))
  · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.ofReal_im,
      zero_div, add_zero, mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, sub_self,
      zpow_ofNat, pow_one, Complex.mul_im, zero_mul, zero_add, zero_sub, Int.cast_one]
      at hre him hm'
    refine (clasp_aux hR hR1 hR' hR1' hcs hcs' ?_ ?_ hm'.symm).elim
    · rw [← him]
      exact hy'
    · rw [hre, abs_neg]
      exact hy
  · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.ofReal_im,
      zero_div, add_zero, mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, sub_self,
      Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, Complex.inv_I, mul_neg, Complex.neg_re,
      Complex.mul_im, zero_mul, zero_add, zero_sub, neg_neg, Complex.neg_im, Int.cast_neg,
      Int.cast_one] at hre him hm'
    refine (clasp_aux hR' hR1' hR hR1 hcs' hcs ?_ ?_ (by linarith)).elim
    · rw [hre]
      exact hy
    · rw [← abs_neg, ← him]
      exact hy'

/-- The clasp tube is an embedding of the solid torus into itself. -/
theorem isEmbedding_claspTube : IsEmbedding claspTube :=
  (continuous_claspTube.isClosedEmbedding injective_claspTube).isEmbedding

/-! ### The clasp knot -/

/-- The clasp curve `z ↦ (exp (3π/2 · Re z), (Im z / 2) · exp (3π/8 · Re z))` in the solid torus
`S¹ × D²`, the core of the clasp tube.  It runs three quarters of a turn forward and back on both
sides of its starting angle, as a thin loop that turns by a quarter turn for each full turn
around the solid torus, so that its two ends hook into each other. -/
noncomputable def claspCurve (z : Circle) : Circle × closedBall (0 : ℂ) 1 :=
  claspTube (z, 0)

/-- The circle coordinate of the clasp curve. -/
theorem claspCurve_fst (z : Circle) : (claspCurve z).1 = Circle.exp (3 * π / 2 * (z : ℂ).re) := by
  simp [claspCurve, claspTube, screw]

/-- The disc coordinate of the clasp curve. -/
theorem claspCurve_snd (z : Circle) : ((claspCurve z).2 : ℂ) =
    (((z : ℂ).im / 2 : ℝ) : ℂ) * Circle.exp (3 * π / 8 * (z : ℂ).re) := by
  simp only [claspCurve, claspTube, screw, unitClosedBall.coe_zero, Complex.zero_re, zero_div,
    add_zero, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.zero_im,
    Complex.ofReal_zero, zero_mul, Circle.coe_exp, Complex.ofReal_mul, mul_eq_mul_left_iff,
    div_eq_zero_iff, Complex.ofReal_eq_zero, OfNat.ofNat_ne_zero, or_false]
  left
  congr 1
  ring

/-- The clasp curve is continuous. -/
theorem continuous_claspCurve : Continuous claspCurve :=
  continuous_claspTube.comp (continuous_id.prodMk continuous_const)

/-- The clasp curve is injective. -/
theorem injective_claspCurve : Function.Injective claspCurve := fun _ _ h =>
  congrArg Prod.fst (injective_claspTube h)

/-- The clasp tube maps the core circle of the solid torus onto the clasp knot. -/
theorem claspTube_image_core :
    claspTube '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} = range claspCurve := by
  ext q
  constructor
  · rintro ⟨⟨z, u⟩, hu, rfl⟩
    have hu' : u = 0 := Subtype.ext hu
    exact ⟨z, by rw [claspCurve, hu']⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, rfl⟩

/-- The clasp knot is tame in the solid torus. -/
theorem exists_isTube_range_claspCurve : ∃ ν, IsTube (range claspCurve) ν :=
  exists_isTube_of_isEmbedding_solidTorus isEmbedding_claspTube claspTube_image_core

/-- The clasp knot as an explicit subset of the solid torus: the points
`(exp (3π/2 · c), (s / 2) · exp (3π/8 · c))` with `c² + s² = 1`. -/
theorem range_claspCurve_eq_setOf :
    range claspCurve = {p : Circle × closedBall (0 : ℂ) 1 | ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      p.1 = Circle.exp (3 * π / 2 * c) ∧
        (p.2 : ℂ) = ((s / 2 : ℝ) : ℂ) * Circle.exp (3 * π / 8 * c)} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, _, (circle_re_im z).2.2, claspCurve_fst z, claspCurve_snd z⟩
  · rintro ⟨c, s, hcs, h1, h2⟩
    obtain ⟨z, rfl, rfl⟩ := exists_circle_re_im hcs
    exact ⟨z, Prod.ext ((claspCurve_fst z).trans h1.symm)
      (Subtype.ext ((claspCurve_snd z).trans h2.symm))⟩

/-- The clasp curve is homotopic to a constant curve in the solid torus: it winds zero times
around the solid torus.  The homotopy shrinks the ellipse of the cover to its centre. -/
theorem exists_nullhomotopy_claspCurve :
    ∃ H : unitInterval × Circle → Circle × closedBall (0 : ℂ) 1, Continuous H ∧
      (∀ z, H (0, z) = claspCurve z) ∧ ∀ z z', H (1, z) = H (1, z') := by
  have hmem : ∀ q : unitInterval × Circle,
      (((1 - (q.1 : ℝ)) * (q.2 : ℂ).im / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    intro q
    obtain ⟨-, hs, -⟩ := circle_re_im q.2
    have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1
    have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    rw [abs_le] at hs
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  refine ⟨fun q => screw ((1 - (q.1 : ℝ)) * (3 * π / 2 * (q.2 : ℂ).re)) ⟨_, hmem q⟩, ?_, ?_, ?_⟩
  · have ht : Continuous fun q : unitInterval × Circle => 1 - (q.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hz : Continuous fun q : unitInterval × Circle => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_screw (ht.mul (continuous_const.mul (Complex.continuous_re.comp hz)))
      (Continuous.subtype_mk (Complex.continuous_ofReal.comp
        ((ht.mul (Complex.continuous_im.comp hz)).div_const 2)) _)
  · intro z
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [claspCurve_fst]
      simp only [screw, Set.Icc.coe_zero, sub_zero, one_mul]
    · rw [claspCurve_snd]
      simp only [screw, Set.Icc.coe_zero, sub_zero, one_mul]
      congr 3
      ring
  · intro z z'
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [screw, Set.Icc.coe_one, sub_self, zero_mul]
    · simp only [screw, Set.Icc.coe_one, sub_self, zero_mul, zero_div, Complex.ofReal_zero]

/-! ### The clasp knot is essential -/

/-- An injective closed curve in the solid torus `S¹ × D²` whose circle coordinate is
`z ↦ exp (θ z)`, for a continuous real function `θ` on the circle, winds zero times around the
solid torus, and is therefore not ambient isotopic, inside the solid torus, to the core circle
`S¹ × {0}`. -/
theorem not_ambientIsotopic_core_of_fst_eq_exp {γ : Circle → Circle × closedBall (0 : ℂ) 1}
    (hγ : Continuous γ) (hinj : Function.Injective γ) {θ : Circle → ℝ} (hθ : Continuous θ)
    (h : ∀ z, (γ z).1 = Circle.exp (θ z)) :
    ¬ AmbientIsotopic (range γ) {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
  rintro ⟨f, hc, h0, h1⟩
  have hH : Continuous fun q : unitInterval × Circle =>
      (f q.1 (Circle.exp ((q.1 : ℝ) * θ q.2), (γ q.2).2)).1 :=
    continuous_fst.comp (hc.comp (continuous_fst.prodMk
      ((Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
        (hθ.comp continuous_snd))).prodMk (continuous_snd.comp (hγ.comp continuous_snd)))))
  have hcore : ∀ z, ((f 1 (γ z)).2 : ℂ) = 0 := by
    intro z
    have : f 1 (γ z) ∈ f 1 '' range γ := ⟨γ z, ⟨z, rfl⟩, rfl⟩
    rw [h1] at this
    exact this
  have hγ1 : ∀ z, (Circle.exp (((1 : unitInterval) : ℝ) * θ z), (γ z).2) = γ z := by
    intro z
    rw [Set.Icc.coe_one, one_mul, ← h z]
  rcases Circle.zpow_homotopic_injective (n := 0)
    (fun q => (f q.1 (Circle.exp ((q.1 : ℝ) * θ q.2), (γ q.2).2)).1) hH
    (fun z => by simp [h0]) (fun z z' hzz' => by
      simp only [hγ1] at hzz'
      have h2 : f 1 (γ z) = f 1 (γ z') :=
        Prod.ext hzz' (Subtype.ext ((hcore z).trans (hcore z').symm))
      exact hinj ((f 1).injective h2)) with h' | h'
  · exact zero_ne_one h'
  · omega

/-- The clasp knot is not ambient isotopic, inside the solid torus, to the core circle. -/
theorem not_ambientIsotopic_range_claspCurve_core :
    ¬ AmbientIsotopic (range claspCurve) {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} :=
  not_ambientIsotopic_core_of_fst_eq_exp continuous_claspCurve injective_claspCurve
    (θ := fun z => 3 * π / 2 * (z : ℂ).re)
    (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)) claspCurve_fst

/-- The real and imaginary parts of `A + B i`, for real `A` and `B`. -/
theorem re_im_ofReal_add_ofReal_mul_I (A B : ℝ) :
    ((A : ℂ) + (B : ℂ) * Complex.I).re = A ∧ ((A : ℂ) + (B : ℂ) * Complex.I).im = B := by
  simp

/-- The real and imaginary parts of `a z̄ + t (A - B i)`, for real `a`, `t`, `A` and `B`. -/
theorem re_im_conj_add (a t A B : ℝ) (z : ℂ) :
    ((a : ℂ) * (starRingEnd ℂ z) + (t : ℂ) * ((A : ℂ) - (B : ℂ) * Complex.I)).re =
        a * z.re + t * A ∧
      ((a : ℂ) * (starRingEnd ℂ z) + (t : ℂ) * ((A : ℂ) - (B : ℂ) * Complex.I)).im =
        -(a * z.im) - t * B := by
  constructor
  · simp
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.conj_im, mul_neg,
      Complex.ofReal_im, Complex.conj_re, zero_mul, add_zero, Complex.sub_im, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, zero_sub, Complex.sub_re, Complex.mul_re, sub_self,
      sub_zero]
    ring

/-- The clasp knot is contained in no embedded ball of the solid torus: it is not inside the
image of any embedding of the closed unit ball of a real normed space.  A ball lifts to the
cover `ℝ × D²` of the solid torus given by the screw map, where the clasp knot lifts to a chain
of ellipses; the lift of the ball that contains one ellipse is disjoint from its translate by a
full turn, which contains the next ellipse, but consecutive ellipses are linked. -/
theorem not_range_claspCurve_subset_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : closedBall (0 : E) 1 → Circle × closedBall (0 : ℂ) 1} (hb : IsEmbedding b) :
    ¬ range claspCurve ⊆ range b := by
  intro hsub
  let φ := hb.toHomeomorph
  let δ : Circle → closedBall (0 : E) 1 := fun z => φ.symm ⟨claspCurve z, hsub ⟨z, rfl⟩⟩
  have hδ : Continuous δ := φ.symm.continuous.comp (continuous_claspCurve.subtype_mk _)
  have hbδ : ∀ z, b (δ z) = claspCurve z := by
    intro z
    have h1 : φ (δ z) = ⟨claspCurve z, hsub ⟨z, rfl⟩⟩ := φ.apply_symm_apply _
    exact congrArg Subtype.val h1
  -- a lift of the circle coordinate of the ball, normalised along the curve
  obtain ⟨α₀, hα₀c, hα₀⟩ := Circle.exists_lift_closedBall (N := fun x => (b x).1)
    (continuous_fst.comp hb.continuous)
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := fun z => α₀ (δ z))
    (g := fun z : Circle => 3 * π / 2 * (z : ℂ).re) (hα₀c.comp hδ)
    (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))
    (fun z => by rw [hα₀, hbδ, claspCurve_fst])
  let α : closedBall (0 : E) 1 → ℝ := fun x => α₀ x - m * (2 * π)
  have hαc : Continuous α := hα₀c.sub continuous_const
  have hα : ∀ x, Circle.exp (α x) = (b x).1 := fun x => by
    rw [← hα₀ x]
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    simp only [α]
    push_cast
    ring
  have hαδ : ∀ z, α (δ z) = 3 * π / 2 * (z : ℂ).re := fun z => by
    simp only [α]
    rw [hm z]
    ring
  -- the disc coordinate of the lifted ball, moved one turn forward
  let w : closedBall (0 : E) 1 → ℂ := fun x =>
    -Complex.I * ((b x).2 : ℂ) * (Circle.exp (-(α x) / 4) : ℂ)
  have hwc : Continuous w :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hb.continuous))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (hαc.neg.div_const 4)))
  -- a function on the cover that vanishes on the first ellipse only
  let F : closedBall (0 : E) 1 → ℂ := fun x =>
    (((2 * (α x + 2 * π) / (3 * π)) ^ 2 + (2 * (w x).re) ^ 2 - 1 : ℝ) : ℂ) +
      (((w x).im : ℝ) : ℂ) * Complex.I
  have hFc : Continuous F := by
    refine (Complex.continuous_ofReal.comp ?_).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hwc)).mul continuous_const)
    exact (((((continuous_const.mul (hαc.add continuous_const)).div_const _).pow 2).add
      ((continuous_const.mul (Complex.continuous_re.comp hwc)).pow 2)).sub continuous_const)
  have hpi : π ≠ 0 := pi_ne_zero
  have hF : ∀ x, F x ≠ 0 := by
    intro x h0
    obtain ⟨e3, e4⟩ := re_im_ofReal_add_ofReal_mul_I
      ((2 * (α x + 2 * π) / (3 * π)) ^ 2 + (2 * (w x).re) ^ 2 - 1) ((w x).im)
    have hre : (2 * (α x + 2 * π) / (3 * π)) ^ 2 + (2 * (w x).re) ^ 2 - 1 = 0 :=
      e3.symm.trans (congrArg Complex.re h0)
    have him : (w x).im = 0 := e4.symm.trans (congrArg Complex.im h0)
    -- the point of the circle over which the zero lies
    obtain ⟨z', hz're, hz'im⟩ := exists_circle_re_im
      (c := 2 * (α x + 2 * π) / (3 * π)) (s := 2 * (w x).re) (by linarith)
    have hwre : (((w x).re : ℝ) : ℂ) = w x := Complex.ext (by simp) (by simp [him])
    have hbz : b x = claspCurve z' := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [claspCurve_fst, ← hα x, hz're]
        refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
        push_cast
        field_simp
        ring
      · rw [claspCurve_snd, hz're, hz'im]
        have e1 : 3 * π / 8 * (2 * (α x + 2 * π) / (3 * π)) = α x / 4 + π / 2 := by
          field_simp
          ring
        have e2 : (Circle.exp (-(α x) / 4) : ℂ) * (Circle.exp (α x / 4) : ℂ) = 1 := by
          rw [← Circle.coe_mul, ← Circle.exp_add, neg_div, neg_add_cancel, Circle.exp_zero,
            Circle.coe_one]
        rw [e1, Circle.exp_add, Circle.coe_mul, coe_exp_pi_div_two, mul_div_cancel_left₀ _
          (two_ne_zero' ℝ), hwre]
        simp only [w]
        rw [show -Complex.I * ((b x).2 : ℂ) * (Circle.exp (-(α x) / 4) : ℂ) *
            ((Circle.exp (α x / 4) : ℂ) * Complex.I) = ((b x).2 : ℂ) *
            ((Circle.exp (-(α x) / 4) : ℂ) * (Circle.exp (α x / 4) : ℂ)) *
            (-(Complex.I * Complex.I)) by ring, e2, Complex.I_mul_I]
        ring
    have hx : x = δ z' := hb.injective (hbz.trans (hbδ z').symm)
    have h5 := hαδ z'
    rw [← hx, hz're] at h5
    have h6 : 3 * π / 2 * (2 * (α x + 2 * π) / (3 * π)) = α x + 2 * π := by
      field_simp
    have := pi_pos
    linarith
  have hFδ : ∀ z : Circle, F (δ z) =
      ((((z : ℂ).re + 4 / 3) ^ 2 - 1 : ℝ) : ℂ) - (((z : ℂ).im / 2 : ℝ) : ℂ) * Complex.I := by
    intro z
    have e2 : (Circle.exp (3 * π / 8 * (z : ℂ).re) : ℂ) *
        (Circle.exp (-(3 * π / 2 * (z : ℂ).re) / 4) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add,
        show 3 * π / 8 * (z : ℂ).re + -(3 * π / 2 * (z : ℂ).re) / 4 = 0 by ring, Circle.exp_zero,
        Circle.coe_one]
    have hw : w (δ z) = -Complex.I * (((z : ℂ).im / 2 : ℝ) : ℂ) := by
      simp only [w]
      rw [hbδ, claspCurve_snd, hαδ]
      linear_combination (-Complex.I * (((z : ℂ).im / 2 : ℝ) : ℂ)) * e2
    have hwre : (w (δ z)).re = 0 := by
      rw [hw]
      simp
    have hwim : (w (δ z)).im = -((z : ℂ).im / 2) := by
      rw [hw]
      simp
    have e5 : 2 * (3 * π / 2 * (z : ℂ).re + 2 * π) / (3 * π) = (z : ℂ).re + 4 / 3 := by
      field_simp
      ring
    simp only [F]
    rw [hwre, hwim, hαδ, e5]
    push_cast
    ring
  -- normalise to the circle and lift
  let N : closedBall (0 : E) 1 → Circle := fun x => Circle.ofConjDivSelf (F x) (hF x)
  have hNc : Continuous N :=
    Continuous.subtype_mk ((Complex.continuous_conj.comp hFc).div hFc hF) _
  obtain ⟨ν, hνc, hν⟩ := Circle.exists_lift_closedBall hNc
  -- the straight homotopy from the conjugation to the function on the second ellipse
  let g : Circle → ℂ := fun z =>
    ((((z : ℂ).re + 4 / 3) ^ 2 - 1 : ℝ) : ℂ) - (((z : ℂ).im / 2 : ℝ) : ℂ) * Complex.I
  have hgc : Continuous g :=
    (Complex.continuous_ofReal.comp ((((Complex.continuous_re.comp
      continuous_subtype_val).add continuous_const).pow 2).sub continuous_const)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp
          continuous_subtype_val).div_const 2)).mul continuous_const)
  have hK : ∀ (t : unitInterval) (z : Circle),
      ((1 - (t : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (z : ℂ)) + ((t : ℝ) : ℂ) * g z ≠ 0 := by
    intro t z h0
    obtain ⟨e3, e4⟩ := re_im_conj_add (1 - (t : ℝ)) (t : ℝ) (((z : ℂ).re + 4 / 3) ^ 2 - 1)
      ((z : ℂ).im / 2) (z : ℂ)
    have hre : (1 - (t : ℝ)) * (z : ℂ).re + (t : ℝ) * (((z : ℂ).re + 4 / 3) ^ 2 - 1) = 0 :=
      e3.symm.trans (congrArg Complex.re h0)
    have him : -((1 - (t : ℝ)) * (z : ℂ).im) - (t : ℝ) * ((z : ℂ).im / 2) = 0 :=
      e4.symm.trans (congrArg Complex.im h0)
    obtain ⟨-, -, hcs⟩ := circle_re_im z
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs : (z : ℂ).im = 0 := by
      have h1 : (z : ℂ).im * (1 - (t : ℝ) / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    rw [hs] at hcs
    have hc : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      have h1 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hc with hc | hc
    · rw [hc] at hre
      nlinarith
    · rw [hc] at hre
      nlinarith
  let H : unitInterval × Circle → Circle := fun q => Circle.ofConjDivSelf _ (hK q.1 q.2)
  have hH : Continuous H := by
    have h1 : Continuous fun q : unitInterval × Circle =>
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (q.2 : ℂ)) + ((q.1 : ℝ) : ℂ) * g q.2 :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
          (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (hgc.comp continuous_snd))
    exact Continuous.subtype_mk ((Complex.continuous_conj.comp h1).div h1 fun q => hK q.1 q.2) _
  have h2 : (2 : ℤ) = 0 := by
    refine Circle.zpow_homotopic_exp_comp H hH (fun z => ?_) (hνc.comp hδ) (fun z => ?_)
    · apply Circle.ext
      have e : ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (z : ℂ) +
          (((0 : unitInterval) : ℝ) : ℂ) * g z = (starRingEnd ℂ) (z : ℂ) := by
        simp
      simp only [H, Circle.ofConjDivSelf_coe]
      rw [e, Complex.conj_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv, div_inv_eq_mul,
        Circle.coe_zpow, zpow_two]
    · rw [Function.comp_apply, hν]
      apply Circle.ext
      have e : ((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (z : ℂ) +
          (((1 : unitInterval) : ℝ) : ℂ) * g z = g z := by
        simp
      simp only [H, N, Circle.ofConjDivSelf_coe, hFδ]
      rw [e]
  omega

end Knot.Pattern
