/-
Coordinates on the page through the two feet of a standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Shapes

/-!
# Coordinates on a folded page

The coordinate `page η ξ h` of the page through the feet of a standing 1-handle is a square of
`η h + i ξ`, up to a reflection.  So the distance `|ξ|` from the middle and the height `|h|` are
functions of it, and one of them with its sign is given by the other one.

## Main definitions

* `FurtherNotions.KirbyErase.pageDistance`, `FurtherNotions.KirbyErase.pageHeight`: the distance from the
  middle of the handle and the height, as functions of the coordinate.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- The distance from the middle of the handle of the points with the coordinate `z`. -/
def pageDistance (z : ℂ) : ℝ :=
  √((‖z‖ - z.im) / 2)

/-- The height of the points with the coordinate `z`. -/
def pageHeight (η : ℝ) (z : ℂ) : ℝ :=
  √((‖z‖ + z.im) / 2) / η

variable {η ξ h : ℝ} {z : ℂ}

/-- The coordinate of the page is a smooth function of the place and the height. -/
theorem contDiff_page (η : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => page η p.1 p.2 :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_const.mul contDiff_fst).mul contDiff_snd).prodMk
      (((contDiff_const.mul contDiff_snd).pow 2).sub (contDiff_fst.pow 2)))

/-- The norm of the coordinate is `(η * h) ^ 2 + ξ ^ 2`. -/
theorem norm_page (η ξ h : ℝ) : ‖page η ξ h‖ = (η * h) ^ 2 + ξ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, page]
  ring

/-- The distance from the middle of the handle, computed from the coordinate. -/
theorem pageDistance_page (η ξ h : ℝ) : pageDistance (page η ξ h) = |ξ| := by
  rw [pageDistance, norm_page, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [page]
  ring

/-- The height without its sign, computed from the coordinate. -/
theorem pageHeight_page (hη : 0 < η) (ξ h : ℝ) : pageHeight η (page η ξ h) = |h| := by
  have e : (‖page η ξ h‖ + (page η ξ h).im) / 2 = (η * h) ^ 2 := by
    rw [norm_page, page]
    ring
  rw [pageHeight, e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hη]
  field_simp

/-- The square of the distance from the middle of the handle. -/
theorem sq_pageDistance (z : ℂ) : pageDistance z ^ 2 = (‖z‖ - z.im) / 2 :=
  Real.sq_sqrt (by linarith [(abs_le.1 (Complex.abs_im_le_norm z)).2])

/-- The square of the height, with the factor `η ^ 2`. -/
theorem sq_pageHeight (hη : η ≠ 0) (z : ℂ) : (η * pageHeight η z) ^ 2 = (‖z‖ + z.im) / 2 := by
  rw [pageHeight, mul_div_cancel₀ _ hη,
    Real.sq_sqrt (by linarith [(abs_le.1 (Complex.abs_im_le_norm z)).1])]

/-- The distance from the middle of the handle is not negative. -/
theorem pageDistance_nonneg (z : ℂ) : 0 ≤ pageDistance z :=
  Real.sqrt_nonneg _

/-- The height, as a function of the coordinate, is not negative. -/
theorem pageHeight_nonneg (hη : 0 < η) (z : ℂ) : 0 ≤ pageHeight η z :=
  div_nonneg (Real.sqrt_nonneg _) hη.le

/-- The square of the real part of the coordinate, in terms of the distance and the height. -/
theorem sq_re (hη : η ≠ 0) (z : ℂ) :
    z.re ^ 2 = (2 * η * pageDistance z * pageHeight η z) ^ 2 := by
  have h1 := sq_pageDistance z
  have h2 := sq_pageHeight hη z
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  calc z.re ^ 2 = 4 * ((‖z‖ - z.im) / 2) * ((‖z‖ + z.im) / 2) := by linear_combination -h3
    _ = (2 * η * pageDistance z * pageHeight η z) ^ 2 := by rw [← h1, ← h2]; ring

/-- The absolute value of the real part of the coordinate, in terms of the distance and the height.
-/
theorem abs_re (hη : 0 < η) (z : ℂ) :
    |z.re| = 2 * η * pageDistance z * pageHeight η z := by
  have h1 := pageDistance_nonneg z
  have h2 := pageHeight_nonneg hη z
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * η * pageDistance z * pageHeight η z),
    ← sq_eq_sq_iff_abs_eq_abs]
  exact sq_re hη.ne' z

/-- The coordinate is determined by the distance from the middle and a height with a sign. -/
theorem page_pageDistance (hη : 0 < η) (hz : 0 < pageDistance z) :
    page η (pageDistance z) (z.re / (2 * η * pageDistance z)) = z := by
  refine Complex.ext ?_ ?_
  · rw [page]
    field_simp
  · have h1 := sq_pageDistance z
    have h2 := sq_pageHeight hη.ne' z
    have h3 := sq_re hη.ne' z
    have h4 : (η * (z.re / (2 * η * pageDistance z))) ^ 2 = (η * pageHeight η z) ^ 2 := by
      rw [← mul_div_assoc, div_pow, mul_pow, h3]
      field_simp
    rw [page, h4, h1, h2]
    ring

/-- The coordinate is determined by the height and a distance with a sign. -/
theorem page_pageHeight (hη : 0 < η) (hz : 0 < pageHeight η z) :
    page η (z.re / (2 * η * pageHeight η z)) (pageHeight η z) = z := by
  refine Complex.ext ?_ ?_
  · rw [page]
    field_simp
  · have h1 := sq_pageDistance z
    have h2 := sq_pageHeight hη.ne' z
    have h3 := sq_re hη.ne' z
    have h4 : (z.re / (2 * η * pageHeight η z)) ^ 2 = pageDistance z ^ 2 := by
      rw [div_pow, h3]
      field_simp
    rw [page, h4, h1, h2]
    ring

/-- The distance from the middle of the handle is a continuous function of the coordinate. -/
theorem continuous_pageDistance : Continuous pageDistance :=
  ((continuous_norm.sub Complex.continuous_im).div_const 2).sqrt

/-- The height is a continuous function of the coordinate. -/
theorem continuous_pageHeight (η : ℝ) : Continuous (pageHeight η) :=
  ((continuous_norm.add Complex.continuous_im).div_const 2).sqrt.div_const η

/-- The distance from the middle of the handle is a smooth function where it is positive. -/
theorem contDiffAt_pageDistance (hz : 0 < pageDistance z) : ContDiffAt ℝ ∞ pageDistance z := by
  have h1 := sq_pageDistance z
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [pageDistance] at hz
  refine ContDiffAt.sqrt (((contDiffAt_norm ℝ h0).sub
    (Complex.imCLM.contDiff.contDiffAt)).div_const 2) ?_
  rw [← h1]
  positivity

/-- The height is a smooth function where it is positive. -/
theorem contDiffAt_pageHeight (hη : 0 < η) (hz : 0 < pageHeight η z) :
    ContDiffAt ℝ ∞ (pageHeight η) z := by
  have h1 := sq_pageHeight hη.ne' z
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [pageHeight] at hz
  have h2 : (‖z‖ + z.im) / 2 ≠ 0 := by
    rw [← h1]
    positivity
  exact (ContDiffAt.sqrt (((contDiffAt_norm ℝ h0).add
    (Complex.imCLM.contDiff.contDiffAt)).div_const 2) h2).div_const η

end FurtherNotions.KirbyErase

end
