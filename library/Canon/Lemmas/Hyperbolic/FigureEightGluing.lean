/-
The volume function of the figure-eight knot as the volume of two ideal tetrahedra.
-/
import Canon.Hyperbolic.FigureEightSurgery
import Canon.Lemmas.Checks.Lobachevsky.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.FigureEightShapes
import Canon.Lemmas.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity

/-!
# The volumes of the incomplete structures of the figure-eight knot

Two ideal tetrahedra with the shapes `z` and `w` are glued to a hyperbolic structure on the
complement of the figure-eight knot.  When the meridian turns by the angle `2y` and does not move
along its axis, the generalized Dehn surgery coefficient is `(π / y, 0)`, both tetrahedra are
isosceles, and their volumes add up to the volume function `Hyperbolic.figureEightVolume y`, which
is defined by an integral over the curve of the A-polynomial.

## Main results

* `Hyperbolic.volume_add_volume_eq_figureEightVolume`: the volume of the structure.
* `Hyperbolic.exists_isFigureEightDehnSurgeryCoefficient_pi_div`: there is such a structure, for
  `y ≠ 0` near `0`.
-/

open Complex MeasureTheory
open scoped OnePoint Real ComplexConjugate

namespace Hyperbolic

namespace FigureEightGluing

/-- A point of the upper half plane with the real part `1/2` has an argument between `0` and
`π/2`. -/
theorem base {z : ℂ} (hz : 0 < z.im) (hre : z.re = 1 / 2) : 0 < arg z ∧ arg z < π / 2 :=
  ⟨(arg_nonneg_iff.2 hz.le).lt_of_ne fun h => hz.ne' (arg_eq_zero_iff_zero_le.1 h.symm).2.symm,
    (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (by rw [hre]; norm_num)))).2⟩

/-- An ideal tetrahedron whose shape `z` has real part `1/2` and argument `α` has the volume
`2 Λ(π/2 - α)`: its angles are `α`, `α` and `π - 2α`. -/
theorem volume_isosceles {z : ℂ} (hz : 0 < z.im) (hre : z.re = 1 / 2) :
    volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), z]) =
      ENNReal.ofReal (2 * lobachevsky (π / 2 - arg z)) := by
  obtain ⟨hpos, hlt⟩ := base hz hre
  have hsin : 0 < Real.sin (arg z) := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (arg z) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  have hnorm : ‖z‖ * Real.cos (arg z) = 1 / 2 := by rw [norm_mul_cos_arg, hre]
  have hv : angleVertex (arg z) (arg z) (π - 2 * arg z) = z := by
    rw [angleVertex, Real.sin_pi_sub, Real.sin_two_mul]
    have : Real.sin (arg z) / (2 * Real.sin (arg z) * Real.cos (arg z)) = ‖z‖ := by
      field_simp
      linarith
    rw [this, norm_mul_exp_arg_mul_I]
  have h := Checks.IdealTetrahedronVolume.volume_idealTetrahedronOfAngles hpos hpos
    (γ := π - 2 * arg z) (by linarith) (by ring)
  rw [idealTetrahedronOfAngles, hv] at h
  rw [h]
  congr 1
  have h2 := lobachevsky_two_mul (π / 2 - arg z)
  rw [show 2 * (π / 2 - arg z) = π - 2 * arg z by ring,
    show π / 2 - arg z + π / 2 = -arg z + π by ring, lobachevsky_add_pi, lobachevsky_neg] at h2
  linarith

end FigureEightGluing

open FigureEightGluing

/-- **The volume function of the figure-eight knot is the volume of its incomplete structures.**
Let two ideal tetrahedra with the shapes `z` and `w` be glued to a hyperbolic structure on the
complement of the figure-eight knot whose generalized Dehn surgery coefficient is `(π / y, 0)`, so
that the meridian is a rotation by the angle `2y`.  Then their volumes add up to the value
`figureEightVolume y` of the volume function, the integral of the source over the curve of the
A-polynomial. -/
theorem volume_add_volume_eq_figureEightVolume {y : ℝ} {z w : ℂ}
    (h : IsFigureEightDehnSurgeryCoefficient z w (π / y, 0)) :
    volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), z]) +
        volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), w]) =
      ENNReal.ofReal (figureEightVolume y) := by
  obtain ⟨hz, hw, hg, -, hd⟩ := h
  have hy : y ≠ 0 := fun h => by simp [h, Real.pi_ne_zero] at hd
  have hlog : log (w * (1 - z)) = (2 * y : ℝ) * I := by
    refine mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_
    have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
    push_cast at hd ⊢
    field_simp at hd
    linear_combination hd
  have hne : w * (1 - z) ≠ 0 := mul_ne_zero (fun h => by simp [h] at hw)
    (fun h => by rw [← sub_eq_zero.1 h] at hz; simp at hz)
  have hM : w * (1 - z) = exp ((2 * y : ℝ) * I) := by rw [← hlog, exp_log hne]
  have hM' : z * (1 - w) = exp (-((2 * y : ℝ) * I)) := by
    rw [exp_neg, ← hM]
    exact eq_inv_of_mul_eq_one_left (by linear_combination hg)
  -- both tetrahedra are isosceles
  have e1 := congrArg re hM
  have e2 := congrArg im hM
  have e3 := congrArg re hM'
  have e4 := congrArg im hM'
  rw [← neg_mul, ← ofReal_neg] at e3 e4
  simp only [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, mul_re, mul_im,
    sub_re, sub_im, one_re, one_im] at e1 e2 e3 e4
  have hzw : w.re = z.re := by linarith
  have hzre : z.re = 1 / 2 := by
    rw [hzw] at e2 e4
    have : (z.im + w.im) * (1 - 2 * z.re) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hwre : w.re = 1 / 2 := hzw.trans hzre
  have hconj : 1 - z = conj z := by
    apply Complex.ext
    · rw [sub_re, one_re, conj_re, hzre]; norm_num
    · simp
  -- the angles at their bases
  have hα : 0 < arg z ∧ arg z < π / 2 := base hz hzre
  have hβ : 0 < arg w ∧ arg w < π / 2 := base hw hwre
  have hdiff : arg w - arg z = 2 * y := by
    have h1 : arg (conj z) = -arg z := by
      rw [arg_conj, if_neg (by linarith [hα.2, Real.pi_pos])]
    have h2 := arg_mul (x := w) (y := conj z) (fun h => by simp [h] at hw)
      (fun h => by simp [(map_eq_zero _).1 h] at hz)
      (by rw [h1]; constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2])
    rw [h1, ← hconj, ← log_im, hlog] at h2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h2
    linarith
  have hcos : Real.cos (arg w) * Real.cos (arg z) = 1 / 4 := by
    have h1 : ‖w‖ * ‖z‖ = 1 := by
      rw [← norm_conj z, ← hconj, ← norm_mul, hM, norm_exp_ofReal_mul_I]
    have h2 := norm_mul_cos_arg w
    have h3 := norm_mul_cos_arg z
    rw [hwre] at h2
    rw [hzre] at h3
    linear_combination (‖z‖ * Real.cos (arg z)) * h2 + 1 / 2 * h3 -
      Real.cos (arg w) * Real.cos (arg z) * h1
  have hθ : Real.arccos (Real.cos (2 * y) - 1 / 2) = π - (arg w + arg z) := by
    rw [← Real.arccos_cos (x := π - (arg w + arg z)) (by linarith [hα.2, hβ.2])
      (by linarith [hα.1, hβ.1]), Real.cos_pi_sub, ← hdiff, Real.cos_add, Real.cos_sub]
    congr 1
    linarith
  rw [volume_isosceles hz hzre, volume_isosceles hw hwre, ← ENNReal.ofReal_add,
    figureEightVolume_eq_two_mul_lobachevsky, hθ]
  · congr 1
    rw [show (π - (arg w + arg z)) / 2 + y = π / 2 - arg z by linarith,
      show (π - (arg w + arg z)) / 2 - y = π / 2 - arg w by linarith]
    ring
  · exact mul_nonneg zero_le_two (lobachevsky_nonneg (by linarith [hα.2]) (by linarith [hα.1]))
  · exact mul_nonneg zero_le_two (lobachevsky_nonneg (by linarith [hβ.2]) (by linarith [hβ.1]))

/-- Near the complete structure there are incomplete structures in which the meridian is a rotation:
when `y ≠ 0` and `cos 2y > 1/4`, two ideal tetrahedra give a structure with the generalized Dehn
surgery coefficient `(π / y, 0)`. -/
theorem exists_isFigureEightDehnSurgeryCoefficient_pi_div {y : ℝ} (hy : y ≠ 0) (hy' : |y| < π / 2)
    (hcos : 1 / 4 < Real.cos (2 * y)) :
    ∃ z w : ℂ, IsFigureEightDehnSurgeryCoefficient z w (π / y, 0) := by
  -- with `s = sin 2y` and `c = cos 2y` the imaginary parts are `√(s² + c - 1/4) ∓ s`
  set s := Real.sin (2 * y) with hs
  set c := Real.cos (2 * y) with hc
  have hr : s ^ 2 < s ^ 2 + c - 1 / 4 := by linarith
  have habs : |s| < √(s ^ 2 + c - 1 / 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) hr
  obtain ⟨h1, h2⟩ := abs_lt.1 habs
  set r := √(s ^ 2 + c - 1 / 4) with hrdef
  have hrsq : r ^ 2 = s ^ 2 + c - 1 / 4 := Real.sq_sqrt (by nlinarith [sq_nonneg s])
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set z : ℂ := ⟨1 / 2, r - s⟩ with hz
  set w : ℂ := ⟨1 / 2, r + s⟩ with hw
  have hzim : 0 < z.im := by rw [hz]; linarith
  have hwim : 0 < w.im := by rw [hw]; linarith
  have hM : w * (1 - z) = exp ((2 * y : ℝ) * I) := by
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re]
      simp only [hz, hw, mul_re, sub_re, sub_im, one_re, one_im]
      linarith
    · rw [exp_ofReal_mul_I_im]
      simp only [hz, hw, mul_im, sub_re, sub_im, one_re, one_im]
      linarith
  have hM' : z * (1 - w) = exp (-((2 * y : ℝ) * I)) := by
    rw [← neg_mul, ← ofReal_neg]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_neg]
      simp only [hz, hw, mul_re, sub_re, sub_im, one_re, one_im]
      linarith
    · rw [exp_ofReal_mul_I_im, Real.sin_neg]
      simp only [hz, hw, mul_im, sub_re, sub_im, one_re, one_im]
      linarith
  have hg : z * w * (z - 1) * (w - 1) = 1 := by
    have h : w * (1 - z) * (z * (1 - w)) = 1 := by rw [hM, hM', ← exp_add, add_neg_cancel, exp_zero]
    linear_combination h
  have hlog : log (w * (1 - z)) = (2 * y : ℝ) * I := by
    rw [hM, log_exp]
    · simp
      linarith [(abs_lt.1 hy').1]
    · simp
      linarith [(abs_lt.1 hy').2]
  have hd : (π / y : ℝ) * log (w * (1 - z)) + (0 : ℝ) * (2 * log (z * (1 - z))) = 2 * π * I := by
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
    rw [hlog]
    push_cast
    field_simp
    ring
  exact ⟨z, w, hzim, hwim, hg,
    FigureEightShapes.linearIndependent_of_combination_eq hzim hwim hg hd, hd⟩

end Hyperbolic
