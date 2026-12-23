import Canon.Lemmas.FockGoncharov.DiscGraph

/-!
# The letter `T` in the closed unit disc

The three segments from the centre of the closed unit disc to the points `1`, `i` and `-1` of the
unit circle form the letter `T`, a star with three segments.  This file gives a retraction of the
disc onto it: below the real axis a point goes to its real part, and above it the three sectors
cut out by the diagonals are folded onto the three segments.

## Main definitions

* `FockGoncharov.Disc.tDir`: the three points `1`, `i`, `-1`.
* `FockGoncharov.Disc.tRetract`: the retraction of the disc onto the letter `T`.
* `FockGoncharov.Disc.negI`: the point `-i`, which is not on the letter `T`.

## Main results

* `FockGoncharov.Disc.tRetract_mem`: the retraction has its values on the letter `T`.
* `FockGoncharov.Disc.tRetract_eq_self`: the retraction fixes the points of the letter `T`.
-/

open scoped unitInterval

noncomputable section

namespace FockGoncharov

namespace Disc

/-- The first coordinate of the retraction of the plane onto the letter `T`. -/
def tU (x y : ℝ) : ℝ :=
  max 0 (x - max y 0) - max 0 (-x - max y 0)

/-- The second coordinate of the retraction of the plane onto the letter `T`. -/
def tV (x y : ℝ) : ℝ :=
  max 0 (y - |x|)

/-- The second coordinate `tV x y` of the retraction of the plane onto the letter `T` is
non-negative. -/
theorem tV_nonneg (x y : ℝ) : 0 ≤ tV x y :=
  le_max_left _ _

/-- The second coordinate `tV x y` of the retraction of the plane onto the letter `T` is at most
`|y|`. -/
theorem tV_le (x y : ℝ) : tV x y ≤ |y| := by
  unfold tV
  rcases le_total 0 (y - |x|) with h | h
  · rw [max_eq_right h]
    have := abs_nonneg x
    have := le_abs_self y
    linarith
  · rw [max_eq_left h]
    exact abs_nonneg y

/-- The first coordinate `tU x y` of the retraction of the plane onto the letter `T` is at most
`|x|` in absolute value. -/
theorem abs_tU_le (x y : ℝ) : |tU x y| ≤ |x| := by
  unfold tU
  have hm : 0 ≤ max y 0 := le_max_right _ _
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (by linarith : -x - max y 0 ≤ 0), sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (le_max_left _ _)]
    exact max_le hx (by linarith)
  · rw [max_eq_left (by linarith : x - max y 0 ≤ 0), zero_sub, abs_neg, abs_of_nonpos hx,
      abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by linarith)

/-- Where the second coordinate `tV x y` of the retraction of the plane onto the letter `T` is
positive, the first coordinate `tU x y` is zero. -/
theorem tU_eq_zero_of_tV_pos {x y : ℝ} (h : 0 < tV x y) : tU x y = 0 := by
  unfold tV at h
  unfold tU
  have h1 : 0 < y - |x| := by
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (lt_irrefl 0)
    · exact h
  have h2 := le_abs_self x
  have h3 := neg_abs_le x
  have h4 : y ≤ max y 0 := le_max_left _ _
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_zero]

/-- The first coordinate of the retraction of the plane onto the letter `T` fixes the points of the
horizontal axis: `tU t 0 = t`. -/
theorem tU_zero_right (t : ℝ) : tU t 0 = t := by
  unfold tU
  rw [max_self, sub_zero, sub_zero]
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]

/-- The second coordinate of the retraction of the plane onto the letter `T` vanishes on the
horizontal axis: `tV t 0 = 0`. -/
theorem tV_zero_right (t : ℝ) : tV t 0 = 0 := by
  unfold tV
  rw [zero_sub]
  exact max_eq_left (neg_nonpos.2 (abs_nonneg t))

/-- The first coordinate of the retraction of the plane onto the letter `T` vanishes on the vertical
axis: `tU 0 t = 0`. -/
theorem tU_zero_left (t : ℝ) : tU 0 t = 0 := by
  unfold tU
  rw [zero_sub, neg_zero, zero_sub, sub_self]

/-- The second coordinate of the retraction of the plane onto the letter `T` fixes the non-negative
part of the vertical axis: `tV 0 t = t` for `0 ≤ t`. -/
theorem tV_zero_left {t : ℝ} (ht : 0 ≤ t) : tV 0 t = t := by
  unfold tV
  rw [abs_zero, sub_zero, max_eq_right ht]

/-- The three points `1`, `i` and `-1` of the unit circle. -/
def tDir : Fin 3 → ℂ :=
  ![1, Complex.I, -1]

/-- Each of the three points `1`, `i` and `-1` of `tDir` has norm `1`. -/
theorem norm_tDir (i : Fin 3) : ‖tDir i‖ = 1 := by
  fin_cases i <;> simp [tDir]

/-- The family `tDir` of the three points `1`, `i` and `-1` of the unit circle is injective. -/
theorem tDir_injective : Function.Injective tDir := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [tDir, Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- The retraction of the closed unit disc onto the letter `T`: the point `x + i y` goes to
`tU x y + i tV x y`. -/
def tRetract : C(Disc, Disc) :=
  ⟨fun z => mk ((tU (z : ℂ).re (z : ℂ).im : ℂ) +
      (tV (z : ℂ).re (z : ℂ).im : ℂ) * Complex.I) (by
    have h1 := abs_tU_le (z : ℂ).re (z : ℂ).im
    have h2 := tV_le (z : ℂ).re (z : ℂ).im
    have h3 := tV_nonneg (z : ℂ).re (z : ℂ).im
    have h4 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by
      have := norm_le_one z
      have := norm_nonneg (z : ℂ)
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h4
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h5 : tU (z : ℂ).re (z : ℂ).im * tU (z : ℂ).re (z : ℂ).im ≤
        (z : ℂ).re * (z : ℂ).re := by
      have := abs_mul_abs_self (tU (z : ℂ).re (z : ℂ).im)
      have := abs_mul_abs_self (z : ℂ).re
      have := abs_nonneg (tU (z : ℂ).re (z : ℂ).im)
      nlinarith
    have h6 : tV (z : ℂ).re (z : ℂ).im * tV (z : ℂ).re (z : ℂ).im ≤
        (z : ℂ).im * (z : ℂ).im := by
      have := abs_mul_abs_self (z : ℂ).im
      nlinarith
    linarith), by
    refine Continuous.subtype_mk ?_ _
    unfold tU tV
    fun_prop⟩

/-- The retraction of the closed unit disc onto the letter `T` sends the point `x + i y` to `tU x y
+ i tV x y`. -/
theorem coe_tRetract (z : Disc) : (tRetract z : ℂ) =
    (tU (z : ℂ).re (z : ℂ).im : ℂ) + (tV (z : ℂ).re (z : ℂ).im : ℂ) * Complex.I :=
  rfl

/-- The retraction onto the letter `T` has its values on the letter `T`. -/
theorem tRetract_mem (z : Disc) :
    tRetract z ∈ (↑(starVertices tDir norm_tDir) ∪
      ⋃ i, Set.range (starEdge tDir norm_tDir i) : Set Disc) := by
  rw [mem_star_iff]
  refine Or.inr ?_
  have hx : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_le_one z)
  have hy : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_le_one z)
  have h1 := abs_tU_le (z : ℂ).re (z : ℂ).im
  have h2 := tV_le (z : ℂ).re (z : ℂ).im
  have h3 := tV_nonneg (z : ℂ).re (z : ℂ).im
  rcases h3.lt_or_eq with hv | hv
  · refine ⟨1, ⟨tV (z : ℂ).re (z : ℂ).im, h3, h2.trans hy⟩, Subtype.ext ?_⟩
    rw [coe_starEdge, coe_tRetract, tU_eq_zero_of_tV_pos hv]
    simp [tDir]
  · rcases le_total 0 (tU (z : ℂ).re (z : ℂ).im) with hu | hu
    · refine ⟨0, ⟨tU (z : ℂ).re (z : ℂ).im, hu, (le_abs_self _).trans (h1.trans hx)⟩,
        Subtype.ext ?_⟩
      rw [coe_starEdge, coe_tRetract, ← hv]
      simp [tDir]
    · refine ⟨2, ⟨-tU (z : ℂ).re (z : ℂ).im, neg_nonneg.2 hu,
        (neg_le_abs _).trans (h1.trans hx)⟩, Subtype.ext ?_⟩
      rw [coe_starEdge, coe_tRetract, ← hv]
      simp [tDir]

/-- The retraction onto the letter `T` fixes the points of the letter `T`. -/
theorem tRetract_eq_self {z : Disc}
    (hz : z ∈ (↑(starVertices tDir norm_tDir) ∪
      ⋃ i, Set.range (starEdge tDir norm_tDir i) : Set Disc)) : tRetract z = z := by
  rw [mem_star_iff] at hz
  have key : ∀ (i : Fin 3) (t : I), tRetract (starEdge tDir norm_tDir i t) =
      starEdge tDir norm_tDir i t := by
    intro i t
    refine Subtype.ext ?_
    rw [coe_tRetract, coe_starEdge]
    fin_cases i
    · simp [tDir, tU_zero_right, tV_zero_right]
    · simp [tDir, tU_zero_left, tV_zero_left t.2.1]
    · simp [tDir, tU_zero_right, tV_zero_right]
  rcases hz with rfl | ⟨i, t, rfl⟩
  · rw [← starEdge_zero tDir norm_tDir 0]
    exact key 0 0
  · exact key i t

/-- The point `-i` of the unit circle. -/
def negI : Disc :=
  mk (-Complex.I) (by simp)

/-- The point `-i` is not a vertex of the letter `T`. -/
theorem negI_notMem_starVertices : negI ∉ starVertices tDir norm_tDir := by
  intro h
  rcases (mem_starVertices _ _).1 h with h0 | ⟨i, hi⟩
  · have h1 : -Complex.I = 0 := congrArg Subtype.val h0
    simp at h1
  · have h1 : -Complex.I = tDir i := congrArg Subtype.val hi
    fin_cases i
    · simp [tDir, Complex.ext_iff] at h1
    · simp [tDir, Complex.ext_iff] at h1
      norm_num at h1
    · simp [tDir, Complex.ext_iff] at h1

end Disc

end FockGoncharov

end
