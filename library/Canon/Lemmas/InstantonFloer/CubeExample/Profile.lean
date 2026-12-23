/-
The equations of a saddle in the ball that is a product near both ends and radial near the sphere.
-/
import Canon.Knot.SaddleCobordism
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-!
# The saddle equations

In the coordinates `q = √3 p` of the ball put `a = q 0`, `y = q 1`, `b = q 2` and
`s = a² + b²`.  The model saddle is `y = a b`, `b² - a² = (2 t - 1) (2 - s)`.  Here the factor
`2 t - 1` is replaced by a function of the time that is `-1` and `1` near the two ends, the factor
`2 - s` by a function that vanishes near the corners, and the surface `y = a b` is sheared so
that near and beyond the corners the zero set is the four rays through the vertices.

## Main definitions and results

* `InstantonFloer.CubeExample.saddleTime`, `bend`, `shear`: the three functions.
* `InstantonFloer.CubeExample.saddleEquation`: the map into `ℂ` with these two components.
* `InstantonFloer.CubeExample.surjective_fderiv_saddleEquation`: it is regular on its zero set.
* `InstantonFloer.CubeExample.zero_of_seven_fourths_le`: near and outside the sphere the zero set
  consists of the rays through the vertices.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace InstantonFloer.CubeExample

/-! ### The three functions -/

/-- `-1` for `t ≤ 1/8`, `1` for `t ≥ 7/8`, `2 t - 1` for `1/4 ≤ t ≤ 3/4`. -/
def saddleTime (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1)) * (2 * t - 1) +
    Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) * if t < 1 / 2 then -1 else 1

/-- `0` for `u ≤ 1/4`, `u` for `u ≥ 1/2`. -/
def bend (u : ℝ) : ℝ := u * Real.smoothTransition (4 * u - 1)

/-- The shear of the twisted rectangle. -/
def shear (s : ℝ) : ℝ := (√((s + bend (2 - s)) / 2))⁻¹

/-- Near the middle time the time function is affine. -/
theorem saddleTime_of_sq_le {t : ℝ} (h : (2 * t - 1) ^ 2 ≤ 1 / 4) :
    saddleTime t = 2 * t - 1 := by
  rw [saddleTime, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Near the first end the time function is `-1`. -/
theorem saddleTime_of_le {t : ℝ} (h : t ≤ 1 / 8) : saddleTime t = -1 := by
  rw [saddleTime, Real.smoothTransition.one_of_one_le (by nlinarith), if_pos (by linarith)]
  ring

/-- Near the second end the time function is `1`. -/
theorem saddleTime_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : saddleTime t = 1 := by
  rw [saddleTime, Real.smoothTransition.one_of_one_le (by nlinarith), if_neg (by linarith)]
  ring

/-- The time function is smooth. -/
theorem contDiff_saddleTime : ContDiff ℝ ∞ saddleTime := by
  have hη : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hlin : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ =>
      (1 - Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1)) * (2 * t - 1) +
        Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) * c := fun c =>
    ((contDiff_const.sub hη).mul (by fun_prop)).add (hη.mul contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · refine (hlin (-1)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    rw [saddleTime, if_pos (show r < 1 / 2 from hr)]
  · refine (contDiff_id.const_smul (2 : ℝ) |>.sub contDiff_const (f := fun x : ℝ => (2 : ℝ) • x)
      (g := fun _ => (1 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with r hr
    obtain ⟨h1, h2⟩ := hr
    exact saddleTime_of_sq_le (by nlinarith)
  · refine (hlin 1).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with r hr
    rw [saddleTime, if_neg (not_lt.2 (le_of_lt (show 1 / 2 < r from hr)))]

/-- The time function lies between `-1` and `1`. -/
theorem abs_saddleTime_le (t : ℝ) : |saddleTime t| ≤ 1 := by
  rw [saddleTime]
  set η := Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) with hη
  have h0 : 0 ≤ η := Real.smoothTransition.nonneg _
  have h1 : η ≤ 1 := Real.smoothTransition.le_one _
  by_cases hτ : |2 * t - 1| ≤ 1
  · obtain ⟨ha, hb⟩ := abs_le.1 hτ
    rw [abs_le]
    constructor <;> split <;> nlinarith
  · have hη1 : η = 1 := Real.smoothTransition.one_of_one_le (by
      nlinarith [sq_abs (2 * t - 1), not_le.1 hτ])
    rw [hη1]
    split <;> norm_num

/-- The time function has the sign of `2 t - 1`. -/
theorem saddleTime_pos {t : ℝ} (h : 1 / 2 < t) : 0 < saddleTime t := by
  rw [saddleTime, if_neg (by linarith)]
  rcases (Real.smoothTransition.nonneg (4 * (2 * t - 1) ^ 2 - 1)).eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [Real.smoothTransition.le_one (4 * (2 * t - 1) ^ 2 - 1)]

/-- The time function has the sign of `2 t - 1`. -/
theorem saddleTime_neg {t : ℝ} (h : t < 1 / 2) : saddleTime t < 0 := by
  rw [saddleTime, if_pos h]
  rcases (Real.smoothTransition.nonneg (4 * (2 * t - 1) ^ 2 - 1)).eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [Real.smoothTransition.le_one (4 * (2 * t - 1) ^ 2 - 1)]

/-- The time function vanishes at the middle time only. -/
theorem saddleTime_eq_zero {t : ℝ} (h : saddleTime t = 0) : t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h' | h' | h'
  · exact absurd h (saddleTime_neg h').ne
  · exact h'
  · exact absurd h (saddleTime_pos h').ne'

/-- The derivative of the time function at the middle time. -/
theorem hasDerivAt_saddleTime_half : HasDerivAt saddleTime 2 (1 / 2) := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with r hr
  obtain ⟨h1, h2⟩ := hr
  exact saddleTime_of_sq_le (by nlinarith)

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The bend vanishes up to `1/4`. -/
theorem bend_of_le {u : ℝ} (h : u ≤ 1 / 4) : bend u = 0 := by
  rw [bend, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The bend is the identity from `1/2` on. -/
theorem bend_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : bend u = u := by
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The bend is non-negative. -/
theorem bend_nonneg (u : ℝ) : 0 ≤ bend u := by
  rcases le_or_gt u (1 / 4) with h | h
  · rw [bend_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

/-- The bend is at most `max u 0`. -/
theorem bend_le (u : ℝ) : bend u ≤ max u 0 := by
  rcases le_or_gt u (1 / 4) with h | h
  · rw [bend_of_le h]
    exact le_max_right _ _
  · exact (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)).trans
      (le_max_left _ _)

/-- The derivative of the bend beyond `1/2`. -/
theorem deriv_bend_of_gt {u : ℝ} (h : 1 / 2 < u) : deriv bend u = 1 := by
  refine ((hasDerivAt_id u).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds h] with r hr
  exact bend_of_ge (le_of_lt hr)

/-- The radicand of the shear is positive. -/
theorem shear_radicand_pos {s : ℝ} (h : 0 ≤ s) : 0 < (s + bend (2 - s)) / 2 := by
  rcases h.eq_or_lt with rfl | h
  · rw [sub_zero, bend_of_ge (by norm_num)]
    norm_num
  · linarith [bend_nonneg (2 - s)]

/-- The shear is positive. -/
theorem shear_pos {s : ℝ} (h : 0 ≤ s) : 0 < shear s :=
  inv_pos.2 (Real.sqrt_pos.2 (shear_radicand_pos h))

/-- The shear is smooth at every non-negative number. -/
theorem contDiffAt_shear {s : ℝ} (h : 0 ≤ s) : ContDiffAt ℝ ∞ shear s :=
  (((contDiffAt_id.add (contDiff_bend.contDiffAt.comp s (by fun_prop))).div_const 2).sqrt
    (shear_radicand_pos h).ne').inv (Real.sqrt_pos.2 (shear_radicand_pos h)).ne'

/-- The square of the shear. -/
theorem shear_sq {s : ℝ} (h : 0 ≤ s) : shear s ^ 2 = 2 / (s + bend (2 - s)) := by
  rw [shear, inv_pow, Real.sq_sqrt (shear_radicand_pos h).le, inv_div]

/-- The shear is `1` up to `3/2`. -/
theorem shear_of_le {s : ℝ} (h : s ≤ 3 / 2) : shear s = 1 := by
  rw [shear, bend_of_ge (by linarith)]
  norm_num

/-! ### The equations -/

/-- `s = a² + b²`. -/
def radSq (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 0 ^ 2 + q 2 ^ 2

/-- `s` is non-negative. -/
theorem radSq_nonneg (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ radSq q := by
  unfold radSq
  positivity

/-- The squared norm in these coordinates. -/
theorem norm_sq_eq_radSq (q : EuclideanSpace ℝ (Fin 3)) : ‖q‖ ^ 2 = radSq q + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, radSq]
  ring

/-- The sheared surface. -/
def planeEquation (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 1 - q 0 * q 2 * shear (radSq q)

/-- The level of the time `t`. -/
def levelEquation (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q 2 ^ 2 - q 0 ^ 2 - saddleTime t * bend (2 - radSq q)

/-- The two equations as a map into `ℂ`. -/
def saddleEquation (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.equivRealProdCLM.symm (planeEquation x.2, levelEquation x.1 x.2)

/-- The zero set of the equations. -/
theorem saddleEquation_eq_zero {x : ℝ × EuclideanSpace ℝ (Fin 3)} :
    saddleEquation x = 0 ↔ planeEquation x.2 = 0 ∧ levelEquation x.1 x.2 = 0 := by
  simp [saddleEquation]

/-- The equation of the surface is smooth. -/
theorem contDiff_planeEquation : ContDiff ℝ ∞ planeEquation := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ radSq := ((hc 0).pow 2).add ((hc 2).pow 2)
  exact (hc 1).sub (((hc 0).mul (hc 2)).mul (contDiff_iff_contDiffAt.2 fun q =>
    ContDiffAt.comp (g := shear) q (contDiffAt_shear (radSq_nonneg q)) hs.contDiffAt))

/-- The equation of the level is smooth in the time and the point. -/
theorem contDiff_levelEquation :
    ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => levelEquation x.1 x.2 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  exact (((hc 2).pow 2).sub ((hc 0).pow 2)).sub ((contDiff_saddleTime.comp contDiff_fst).mul
    (contDiff_bend.comp (contDiff_const.sub (((hc 0).pow 2).add ((hc 2).pow 2)))))

/-- The equations are smooth. -/
theorem contDiff_saddleEquation : ContDiff ℝ ∞ saddleEquation :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_planeEquation.comp contDiff_snd).prodMk contDiff_levelEquation)

/-- On the sheared surface `y² ≤ s / 2`. -/
theorem sq_one_le_of_plane {q : EuclideanSpace ℝ (Fin 3)} (h : planeEquation q = 0) :
    q 1 ^ 2 ≤ radSq q / 2 := by
  have hy : q 1 = q 0 * q 2 * shear (radSq q) := by
    unfold planeEquation at h
    linarith
  rw [hy, mul_pow, shear_sq (radSq_nonneg q)]
  have hd : 0 < radSq q + bend (2 - radSq q) := by
    linarith [shear_radicand_pos (radSq_nonneg q)]
  rw [mul_div_assoc', div_le_iff₀ hd]
  have := mul_nonneg (radSq_nonneg q) (bend_nonneg (2 - radSq q))
  have hs : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
  nlinarith [sq_nonneg (q 0 ^ 2 - q 2 ^ 2)]

/-- From `s = 7/4` on the zero set is the four rays through the vertices. -/
theorem zero_of_seven_fourths_le {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h : 7 / 4 ≤ radSq q) :
    (planeEquation q = 0 ∧ levelEquation t q = 0) ↔
      q 2 ^ 2 = q 0 ^ 2 ∧ q 1 ^ 2 = q 0 ^ 2 ∧ 0 ≤ q 0 * q 1 * q 2 := by
  have hb : bend (2 - radSq q) = 0 := bend_of_le (by linarith)
  have hs : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
  have hμ : shear (radSq q) ^ 2 = 2 / radSq q := by rw [shear_sq (radSq_nonneg q), hb, add_zero]
  have hμ0 := shear_pos (radSq_nonneg q)
  rw [planeEquation, levelEquation, hb, mul_zero, sub_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hy, hl⟩
    refine ⟨hl, ?_, ?_⟩
    · rw [hy, mul_pow, hμ, mul_div_assoc', div_eq_iff (by linarith)]
      rw [hs, mul_pow, hl]
      ring
    · rw [hy]
      nlinarith [mul_nonneg (sq_nonneg (q 0 * q 2)) hμ0.le]
  · rintro ⟨hl, hy, hp⟩
    refine ⟨?_, hl⟩
    have h2 : (q 0 * q 2 * shear (radSq q)) ^ 2 = q 1 ^ 2 := by
      rw [mul_pow, hμ, mul_div_assoc', div_eq_iff (by linarith), hy, hs, mul_pow, hl]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact h3.symm
    · have h4 : (q 0 * q 2) ^ 2 * shear (radSq q) ≤ 0 := by
        nlinarith
      have h5 : q 0 * q 2 = 0 := by
        by_contra hne
        have : 0 < (q 0 * q 2) ^ 2 * shear (radSq q) := by positivity
        linarith
      rw [h5, zero_mul] at h3 ⊢
      linarith

/-! ### Regularity -/

/-- The derivative of the equations along a line. -/
theorem fderiv_saddleEquation_line (t : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) {c : ℂ}
    (h : HasDerivAt (fun r : ℝ => saddleEquation ((t, q) + r • v)) c 0) :
    fderiv ℝ saddleEquation (t, q) v = c := by
  have h1 := (contDiff_saddleEquation.differentiable (by simp) (t, q)).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (t, q) + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (t, q)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 h1 h2 (by simp)).unique h

/-- The derivative of a pair of real functions as a complex number. -/
theorem hasDerivAt_equiv_symm {f g : ℝ → ℝ} {f' g' r : ℝ} (hf : HasDerivAt f f' r)
    (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => Complex.equivRealProdCLM.symm (f s, g s))
      (Complex.equivRealProdCLM.symm (f', g')) r :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt r (hf.prodMk hg)

/-- Off the axis `a = b = 0` the differential of the equations is surjective already on the
space directions. -/
theorem surjective_fderiv_saddleEquation_space {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : saddleEquation x = 0) (hne : x.2 0 ≠ 0 ∨ x.2 2 ≠ 0) (c : ℂ) :
    ∃ v, fderiv ℝ saddleEquation x (0, v) = c := by
  obtain ⟨t, q⟩ := x
  rw [saddleEquation_eq_zero] at hx
  obtain ⟨hp, hl⟩ := hx
  dsimp only at hp hl hne
  set e : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 3) := fun i => (0, EuclideanSpace.single i 1) with he
  have hy : fderiv ℝ saddleEquation (t, q) (e 1) = 1 := by
    refine fderiv_saddleEquation_line t q _ ?_
    have h := hasDerivAt_equiv_symm ((hasDerivAt_id (0 : ℝ)).const_add (planeEquation q))
      (hasDerivAt_const (0 : ℝ) (levelEquation t q))
    refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
    · simp [he, saddleEquation, planeEquation, levelEquation, radSq]
      ring_nf
    · simp [Complex.ext_iff]
  suffices ∃ i, (fderiv ℝ saddleEquation (t, q) (e i)).im ≠ 0 by
    obtain ⟨i, hv⟩ := this
    set L := fderiv ℝ saddleEquation (t, q) with hL
    refine ⟨(c.re - c.im / (L (e i)).im * (L (e i)).re) • EuclideanSpace.single 1 (1 : ℝ) +
      (c.im / (L (e i)).im) • EuclideanSpace.single i (1 : ℝ), ?_⟩
    have hw : ∀ (r : ℝ) (k : Fin 3), ((0 : ℝ), r • EuclideanSpace.single k (1 : ℝ)) = r • e k :=
      fun r k => by simp [he]
    rw [show ((0 : ℝ), (c.re - c.im / (L (e i)).im * (L (e i)).re) •
        EuclideanSpace.single 1 (1 : ℝ) + (c.im / (L (e i)).im) •
        EuclideanSpace.single i (1 : ℝ)) =
          (c.re - c.im / (L (e i)).im * (L (e i)).re) • e 1 + (c.im / (L (e i)).im) • e i by
      rw [← hw, ← hw, Prod.mk_add_mk, add_zero], map_add, map_smul, map_smul, hy]
    apply Complex.ext <;> simp [hv]
  have hD : HasDerivAt bend (deriv bend (2 - radSq q)) (2 - radSq q) :=
    (contDiff_bend.differentiable (by simp) _).hasDerivAt
  set D := deriv bend (2 - radSq q) with hDdef
  -- the derivative of the level along the two axes and in time
  have key : ∀ (i : Fin 3) (c : ℝ), i = 0 ∧ c = -(2 * q 0) * (1 - saddleTime t * D) ∨
      i = 2 ∧ c = 2 * q 2 * (1 + saddleTime t * D) → c ≠ 0 →
      (fderiv ℝ saddleEquation (t, q) (e i)).im ≠ 0 := by
    intro i c hi hc
    have hpl : DifferentiableAt ℝ
        (fun r : ℝ => planeEquation (q + r • EuclideanSpace.single i (1 : ℝ))) 0 := by
      have hd : DifferentiableAt ℝ planeEquation q :=
        contDiff_planeEquation.differentiable (by simp) q
      refine DifferentiableAt.comp (g := planeEquation) 0 (by simpa using hd) ?_
      fun_prop
    have hlv : HasDerivAt (fun r : ℝ => levelEquation t (q + r • EuclideanSpace.single i (1 : ℝ)))
        c 0 := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ha := ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).pow 2
        have hs := (ha.add_const (q 2 ^ 2)).const_sub 2
        have hb := HasDerivAt.comp (h₂ := bend) (0 : ℝ)
          (by simpa [radSq] using hD) hs
        have := (ha.const_sub (q 2 ^ 2)).sub (hb.const_mul (saddleTime t))
        refine (this.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
        · simp [levelEquation, radSq]
        · simp [hDdef, radSq]
          ring
      · have ha := ((hasDerivAt_id (0 : ℝ)).const_add (q 2)).pow 2
        have hs := (ha.const_add (q 0 ^ 2)).const_sub 2
        have hb := HasDerivAt.comp (h₂ := bend) (0 : ℝ)
          (by simpa [radSq] using hD) hs
        have := (ha.sub_const (q 0 ^ 2)).sub (hb.const_mul (saddleTime t))
        refine (this.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
        · simp [levelEquation, radSq]
        · simp [hDdef, radSq]
          ring
    have h := hasDerivAt_equiv_symm hpl.hasDerivAt hlv
    rw [fderiv_saddleEquation_line t q (e i) (h.congr_of_eventuallyEq (.of_forall fun r => by
      simp [he, saddleEquation]))]
    simpa using hc
  have hκ := abs_le.1 (abs_saddleTime_le t)
  have hsd : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
  have hl' : q 2 ^ 2 - q 0 ^ 2 = saddleTime t * bend (2 - radSq q) := by
    unfold levelEquation at hl
    linarith
  -- on the axes the level lies where the bend is the identity
  have hax : q 0 = 0 ∨ q 2 = 0 → 1 / 2 < 2 - radSq q := by
    intro h
    by_contra hu
    have hb1 := bend_le (2 - radSq q)
    have hb0 := bend_nonneg (2 - radSq q)
    have hm : max (2 - radSq q) 0 ≤ 1 / 2 := max_le (not_lt.1 hu) (by norm_num)
    rcases h with h | h <;> rw [h] at hl' hsd <;> nlinarith
  by_cases ha : q 0 = 0
  · have hu := hax (Or.inl ha)
    have hDv : D = 1 := deriv_bend_of_gt hu
    have hbv := bend_of_ge hu.le
    rw [hbv, ha] at hl'
    rw [ha] at hsd
    by_cases hb : q 2 = 0
    · exact absurd hb (hne.resolve_left (not_not.2 ha))
    · refine ⟨2, key 2 _ (Or.inr ⟨rfl, rfl⟩) ?_⟩
      rw [hDv]
      refine mul_ne_zero (mul_ne_zero two_ne_zero hb) ?_
      intro h0
      have : saddleTime t = -1 := by linarith
      rw [this] at hl'
      nlinarith
  by_cases hb : q 2 = 0
  · have hu := hax (Or.inr hb)
    have hDv : D = 1 := deriv_bend_of_gt hu
    rw [bend_of_ge hu.le, hb] at hl'
    rw [hb] at hsd
    refine ⟨0, key 0 _ (Or.inl ⟨rfl, rfl⟩) ?_⟩
    rw [hDv]
    refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero ha)) ?_
    intro h0
    have : saddleTime t = 1 := by linarith
    rw [this] at hl'
    nlinarith
  rcases eq_or_ne (saddleTime t * D) 1 with h1 | h1
  · refine ⟨2, key 2 _ (Or.inr ⟨rfl, rfl⟩) ?_⟩
    rw [h1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hb) (by norm_num)
  · exact ⟨0, key 0 _ (Or.inl ⟨rfl, rfl⟩)
      (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero ha)) (sub_ne_zero.2 (Ne.symm h1)))⟩

/-- **Regularity.**  On their zero set the differential of the equations is surjective. -/
theorem surjective_fderiv_saddleEquation {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : saddleEquation x = 0) : Function.Surjective (fderiv ℝ saddleEquation x) := by
  intro c
  by_cases hne : x.2 0 ≠ 0 ∨ x.2 2 ≠ 0
  · obtain ⟨v, hv⟩ := surjective_fderiv_saddleEquation_space hx hne c
    exact ⟨(0, v), hv⟩
  -- the saddle point
  obtain ⟨t, q⟩ := x
  obtain ⟨hp, hl⟩ := saddleEquation_eq_zero.1 hx
  rw [not_or, not_not, not_not] at hne
  dsimp only at hp hl hne
  obtain ⟨ha, hb⟩ := hne
  have hs : radSq q = 0 := by simp [radSq, ha, hb]
  have hbv : bend (2 - radSq q) = 2 := by rw [hs, sub_zero, bend_of_ge (by norm_num)]
  have ht : t = 1 / 2 := saddleTime_eq_zero (by
    simp only [levelEquation, ha, hb, hbv] at hl
    linarith)
  have hy : fderiv ℝ saddleEquation (t, q) (0, EuclideanSpace.single 1 1) = 1 := by
    refine fderiv_saddleEquation_line t q _ ?_
    refine ((hasDerivAt_equiv_symm ((hasDerivAt_id (0 : ℝ)).const_add (planeEquation q))
      (hasDerivAt_const (0 : ℝ) (levelEquation t q))).congr_of_eventuallyEq
      (.of_forall fun r => ?_)).congr_deriv ?_
    · simp [saddleEquation, planeEquation, levelEquation, radSq, ha, hb]
    · simp [Complex.ext_iff]
  have ht' : fderiv ℝ saddleEquation (t, q) (1, 0) =
      Complex.equivRealProdCLM.symm (0, -4) := by
    refine fderiv_saddleEquation_line t q _ ?_
    have h := hasDerivAt_equiv_symm (hasDerivAt_const (0 : ℝ) (planeEquation q))
      (((HasDerivAt.comp (h₂ := saddleTime) (0 : ℝ) (by simpa [ht] using hasDerivAt_saddleTime_half)
        ((hasDerivAt_id (0 : ℝ)).const_add t)).mul_const (bend (2 - radSq q))).const_sub
          (q 2 ^ 2 - q 0 ^ 2))
    refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
    · simp [saddleEquation, levelEquation]
    · simp [hbv]
      norm_num
  refine ⟨c.re • ((0 : ℝ), EuclideanSpace.single 1 (1 : ℝ)) + (-c.im / 4) • ((1 : ℝ), 0), ?_⟩
  rw [map_add, map_smul, map_smul, hy, ht']
  apply Complex.ext <;> simp

end InstantonFloer.CubeExample
