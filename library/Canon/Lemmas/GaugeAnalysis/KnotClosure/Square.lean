/-
Shrinking squares to their centre along rays.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Levels of the square

The function `L (u, v) = 1 - (1 - u²) (1 - v²)` is the smooth level function of the square
`|u|, |v| ≤ 1`: its level `1` is the boundary and it increases along the rays from the centre.
The point of level `σ` on the ray through the unit vector `q` has an algebraic radius, smooth
except at `σ = 1` over the diagonals.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.squareLevel`, `GaugeAnalysis.KnotClosure.squarePoint`: the level function
  and the point of given level on a ray, with its characterisation.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

/-- The level function of the square. -/
def squareLevel (p : ℂ) : ℝ := p.re ^ 2 + p.im ^ 2 - p.re ^ 2 * p.im ^ 2

/-- The radius at the level `σ` of the ray through the unit vector `q`. -/
def squareRadius (σ : ℝ) (q : ℂ) : ℝ :=
  Real.sqrt (2 * σ / (1 + Real.sqrt (1 - 4 * σ * (q.re ^ 2 * q.im ^ 2))))

/-- The point of level `σ` on the ray through the unit vector `q`. -/
def squarePoint (σ : ℝ) (q : ℂ) : ℂ := (squareRadius σ q : ℂ) * q

variable {σ : ℝ} {q : ℂ}

/-- The real part of a point of a ray. -/
theorem re_squarePoint (σ : ℝ) (q : ℂ) : (squarePoint σ q).re = squareRadius σ q * q.re := by
  simp [squarePoint]

/-- The imaginary part of a point of a ray. -/
theorem im_squarePoint (σ : ℝ) (q : ℂ) : (squarePoint σ q).im = squareRadius σ q * q.im := by
  simp [squarePoint]

/-- The square under the root is not negative. -/
theorem discriminant_nonneg (h₁ : σ ≤ 1) (hq : q.re ^ 2 + q.im ^ 2 = 1) :
    0 ≤ 1 - 4 * σ * (q.re ^ 2 * q.im ^ 2) := by
  have h : q.re ^ 2 * q.im ^ 2 * σ ≤ q.re ^ 2 * q.im ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  nlinarith [sq_nonneg (q.re ^ 2 - q.im ^ 2)]

/-- The square of the radius. -/
theorem squareRadius_sq (h₀ : 0 < σ) :
    squareRadius σ q ^ 2 =
      2 * σ / (1 + Real.sqrt (1 - 4 * σ * (q.re ^ 2 * q.im ^ 2))) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

/-- The radius is positive. -/
theorem squareRadius_pos (h₀ : 0 < σ) : 0 < squareRadius σ q :=
  Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))

/-- The point lies on its level. -/
theorem squareLevel_squarePoint (h₀ : 0 < σ) (h₁ : σ ≤ 1) (hq : q.re ^ 2 + q.im ^ 2 = 1) :
    squareLevel (squarePoint σ q) = σ := by
  have hs := Real.sq_sqrt (discriminant_nonneg h₁ hq)
  have hx := squareRadius_sq (q := q) h₀
  have hpos : (1 + Real.sqrt (1 - 4 * σ * (q.re ^ 2 * q.im ^ 2))) ≠ 0 := by positivity
  have e : squareLevel (squarePoint σ q) = squareRadius σ q ^ 2 -
      (squareRadius σ q ^ 2) ^ 2 * (q.re ^ 2 * q.im ^ 2) := by
    rw [squareLevel, re_squarePoint, im_squarePoint]
    linear_combination (squareRadius σ q ^ 2) * hq
  rw [e, hx]
  generalize Real.sqrt (1 - 4 * σ * (q.re ^ 2 * q.im ^ 2)) = S at hs hpos ⊢
  field_simp
  linear_combination (-1) * hs

/-- A coordinate of a point of level at most `1` is at most `1`, and below that below `1`. -/
theorem squareRadius_mul_sq_le {a b : ℝ} (h₀ : 0 < σ) (h₁ : σ ≤ 1) (hq : a + b = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * σ * a / (1 + Real.sqrt (1 - 4 * σ * (a * b))) ≤ 1 ∧
      (σ < 1 → 2 * σ * a / (1 + Real.sqrt (1 - 4 * σ * (a * b))) < 1) := by
  obtain rfl : b = 1 - a := by linarith
  set s := Real.sqrt (1 - 4 * σ * (a * (1 - a)))
  have hpos : 0 < 1 + s := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 ≤ 1 - 4 * σ * (a * (1 - a)) := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha hb), sq_nonneg (2 * a - 1)]
  have hs : s ^ 2 = 1 - 4 * σ * (a * (1 - a)) := Real.sq_sqrt hd
  refine ⟨(div_le_one hpos).2 ?_, fun h => (div_lt_one hpos).2 ?_⟩
  · by_contra hlt
    have h2 : s < 2 * σ * a - 1 := by linarith [not_le.1 hlt]
    nlinarith [mul_nonneg (mul_nonneg h₀.le (sq_nonneg a)) (sub_nonneg.2 h₁),
      mul_lt_mul'' h2 h2 hs0 hs0]
  · by_contra hlt
    have h2 : 0 ≤ 2 * σ * a - 1 - s := by linarith [not_lt.1 hlt]
    have h3 : 0 < a := by nlinarith
    nlinarith [mul_pos (mul_pos h₀ (mul_pos h3 h3)) (sub_pos.2 h), mul_nonneg h2 hs0, mul_nonneg h2 h2]

/-- The point lies in the square, and inside it below the level `1`. -/
theorem squarePoint_mem (h₀ : 0 < σ) (h₁ : σ ≤ 1) (hq : q.re ^ 2 + q.im ^ 2 = 1) :
    (squarePoint σ q).re ^ 2 ≤ 1 ∧ (squarePoint σ q).im ^ 2 ≤ 1 ∧
      (σ < 1 → (squarePoint σ q).re ^ 2 < 1 ∧ (squarePoint σ q).im ^ 2 < 1) := by
  have hx := squareRadius_sq (q := q) h₀
  have hu := squareRadius_mul_sq_le (σ := σ) h₀ h₁ hq (sq_nonneg q.re) (sq_nonneg q.im)
  have hv := squareRadius_mul_sq_le (σ := σ) h₀ h₁ (a := q.im ^ 2) (b := q.re ^ 2)
    (by linarith) (sq_nonneg q.im) (sq_nonneg q.re)
  rw [mul_comm (q.im ^ 2) (q.re ^ 2)] at hv
  rw [re_squarePoint, im_squarePoint, mul_pow, mul_pow, hx, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact ⟨hu.1, hv.1, fun h => ⟨hu.2 h, hv.2 h⟩⟩

/-- A point of the square other than the centre is the point of its level on its ray. -/
theorem squarePoint_squareLevel {p : ℂ} (hp : p ≠ 0) (hu : p.re ^ 2 ≤ 1) (hv : p.im ^ 2 ≤ 1) :
    squarePoint (squareLevel p) (p / (‖p‖ : ℂ)) = p := by
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hsq : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re]; ring
  have hre : (p / (‖p‖ : ℂ)).re = p.re / ‖p‖ := Complex.div_ofReal_re _ _
  have him : (p / (‖p‖ : ℂ)).im = p.im / ‖p‖ := Complex.div_ofReal_im _ _
  set x := ‖p‖ ^ 2 with hx
  set m := p.re ^ 2 / x * (p.im ^ 2 / x) with hm
  have hx0 : 0 < x := by positivity
  have hL : squareLevel p = x - x ^ 2 * m := by
    rw [squareLevel, hm, ← hsq]; field_simp
  have h2 : 0 ≤ 1 - 2 * (x * m) := by
    have e : x * m = p.re ^ 2 * p.im ^ 2 / x := by rw [hm]; field_simp
    have h4 : 2 * (p.re ^ 2 * p.im ^ 2) ≤ x := by
      rw [hsq]
      nlinarith [mul_nonneg (sq_nonneg p.re) (sub_nonneg.2 hv),
        mul_nonneg (sq_nonneg p.im) (sub_nonneg.2 hu)]
    rw [e, sub_nonneg, mul_div_assoc', div_le_one hx0]
    exact h4
  have hroot : Real.sqrt (1 - 4 * squareLevel p * m) = 1 - 2 * (x * m) := by
    rw [← Real.sqrt_sq h2, hL]
    ring_nf
  have hrad : squareRadius (squareLevel p) (p / (‖p‖ : ℂ)) = ‖p‖ := by
    rw [squareRadius, hre, him, div_pow, div_pow, ← hm, hroot, ← Real.sqrt_sq hn.le]
    congr 1
    rw [div_eq_iff (by linarith), hL]
    ring
  rw [squarePoint, hrad, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

/-- The point of given level on a ray is smooth away from level `1` on the diagonals. -/
theorem contDiffAt_squarePoint (h₀ : 0 < σ) (hd : 0 < 1 - 4 * σ * (q.re ^ 2 * q.im ^ 2)) :
    ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => squarePoint a.1 a.2) (σ, q) := by
  have hre : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => a.2.re) (σ, q) :=
    (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  have him : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => a.2.im) (σ, q) :=
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ∞
      (fun a : ℝ × ℂ => 1 - 4 * a.1 * (a.2.re ^ 2 * a.2.im ^ 2)) (σ, q) :=
    contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).mul ((hre.pow 2).mul (him.pow 2)))
  have hr : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => squareRadius a.1 a.2) (σ, q) :=
    ((contDiffAt_const.mul contDiffAt_fst).div
      (contDiffAt_const.add (hs.sqrt hd.ne')) (by positivity)).sqrt
        (div_pos (by linarith) (by positivity)).ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (σ, q) hr).mul contDiffAt_snd

/-- The square under the root is positive inside the square, and on its boundary off the
diagonals. -/
theorem discriminant_pos (h₀ : 0 < σ) (hq : q.re ^ 2 + q.im ^ 2 = 1)
    (h : σ < 1 ∨ (σ = 1 ∧ q.re ^ 2 ≠ q.im ^ 2)) :
    0 < 1 - 4 * σ * (q.re ^ 2 * q.im ^ 2) := by
  rcases h with h | ⟨rfl, h⟩
  · nlinarith [mul_le_mul_of_nonneg_left h.le (mul_nonneg (sq_nonneg q.re) (sq_nonneg q.im)),
      sq_nonneg (q.re ^ 2 - q.im ^ 2), mul_nonneg (sq_nonneg q.re) (sq_nonneg q.im)]
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
    nlinarith

end GaugeAnalysis.KnotClosure

end
