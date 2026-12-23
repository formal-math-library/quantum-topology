/-
The pages of small angle against horizontal planes.
-/
import Canon.Lemmas.Kirby.DualHandles.PagePoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pages of small angle and planes

Over the annulus `1/4 ≤ ‖h‖² ≤ 1/3` of the flat disc the page of a small angle `τ` is close to
the plane of height proportional to `τ`.  Every combination of the page map and the flat map
`(τ, h) ↦ (h, κ τ)` is injective there.

## Main definitions

* `Kirby.DualHandles.levelPoint`, `Kirby.DualHandles.pageSlope`.

## Main results

* `Kirby.DualHandles.pageHeight_sub_ge`: the height grows with the angle.
* `Kirby.DualHandles.eq_of_segment_pagePoint`: injectivity of the combinations.
-/

open Real PolyLink

noncomputable section

namespace Kirby.DualHandles

/-- The point over `h` at height `z`. -/
def levelPoint (h : ℂ) (z : ℝ) : R3 := !₂[h.re, h.im, z]

@[simp] theorem levelPoint_zero (h : ℂ) (z : ℝ) : levelPoint h z 0 = h.re := by simp [levelPoint]

@[simp] theorem levelPoint_one (h : ℂ) (z : ℝ) : levelPoint h z 1 = h.im := by simp [levelPoint]

@[simp] theorem levelPoint_two (h : ℂ) (z : ℝ) : levelPoint h z 2 = z := by simp [levelPoint]

/-- The height of a page over the squared radius `N`, as a multiple of the sine of its angle. -/
def pageSlope (τ N : ℝ) : ℝ := (1 - N) / pageDen τ N

/-- The height of a page point. -/
theorem pagePoint_two (τ : ℝ) (h : ℂ) :
    pagePoint τ h 2 = pageSlope τ (‖h‖ ^ 2) * sin τ := by
  simp [pagePoint, pageSlope, div_mul_eq_mul_div]

/-- The horizontal part of a page point. -/
theorem pagePoint_horiz (τ : ℝ) (h : ℂ) :
    pagePoint τ h 0 = 2 / pageDen τ (‖h‖ ^ 2) * h.re ∧
      pagePoint τ h 1 = 2 / pageDen τ (‖h‖ ^ 2) * h.im := by
  simp [pagePoint]

variable {τ σ N M : ℝ}

/-- The cosine of a small angle. -/
theorem cos_mem_of_small (hτ : |τ| ≤ 1 / 1000) :
    cos τ ∈ Set.Icc (1999999 / 2000000 : ℝ) 1 := by
  refine ⟨le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := τ)), Real.cos_le_one τ⟩
  have := abs_le.1 hτ
  nlinarith

/-- The sine of a small angle. -/
theorem abs_sin_le_of_small (hτ : |τ| ≤ 1 / 1000) : |sin τ| ≤ 1 / 1000 :=
  (Real.abs_sin_le_abs).trans hτ

/-- The sine increases at rate almost one near zero. -/
theorem sin_sub_ge (hσ : |σ| ≤ 1 / 1000) (hτ : |τ| ≤ 1 / 1000) (h : σ ≤ τ) :
    999 / 1000 * (τ - σ) ≤ sin τ - sin σ := by
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-(1 / 1000)) (1 / 1000))
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    (fun x hx => ?_) σ (abs_le.1 hσ) τ (abs_le.1 hτ) h
  rw [interior_Icc] at hx
  rw [Real.deriv_sin]
  linarith [(cos_mem_of_small (abs_le.2 ⟨hx.1.le, hx.2.le⟩)).1]

/-- The cosine changes little near zero. -/
theorem abs_cos_sub_le_of_small (hσ : |σ| ≤ 1 / 1000) (hτ : |τ| ≤ 1 / 1000) :
    |cos τ - cos σ| ≤ 1 / 1000 * |τ - σ| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h1 : |sin ((τ + σ) / 2)| ≤ 1 / 1000 := by
    refine abs_sin_le_of_small ?_
    have a := abs_le.1 hσ
    have b := abs_le.1 hτ
    rw [abs_le]
    constructor <;> linarith
  have h2 : |sin ((τ - σ) / 2)| ≤ |τ - σ| / 2 := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    rw [abs_div, abs_two]
  calc |(-2 : ℝ)| * |sin ((τ + σ) / 2)| * |sin ((τ - σ) / 2)| ≤ 2 * (1 / 1000) * (|τ - σ| / 2) := by
        gcongr
        norm_num
    _ = 1 / 1000 * |τ - σ| := by ring

/-- The denominator is nearly two. -/
theorem pageDen_mem (hτ : |τ| ≤ 1 / 1000) (h0 : 1 / 4 ≤ N) (h1 : N ≤ 1 / 3) :
    pageDen τ N ∈ Set.Icc (1999999 / 1000000 : ℝ) 2 := by
  obtain ⟨c1, c2⟩ := cos_mem_of_small hτ
  unfold pageDen
  constructor <;> nlinarith

/-- The slope lies between `33/100` and `3751/10000`. -/
theorem pageSlope_mem (hτ : |τ| ≤ 1 / 1000) (h0 : 1 / 4 ≤ N) (h1 : N ≤ 1 / 3) :
    pageSlope τ N ∈ Set.Icc (33 / 100 : ℝ) (3751 / 10000) := by
  obtain ⟨d1, d2⟩ := pageDen_mem hτ h0 h1
  unfold pageSlope
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- The slope changes little. -/
theorem abs_pageSlope_sub_le (hσ : |σ| ≤ 1 / 1000) (hτ : |τ| ≤ 1 / 1000) (hM0 : 1 / 4 ≤ M)
    (hM1 : M ≤ 1 / 3) (hN0 : 1 / 4 ≤ N) (hN1 : N ≤ 1 / 3) :
    |pageSlope τ N - pageSlope σ M| ≤ |N - M| + 1 / 1000 * |τ - σ| := by
  obtain ⟨d1, d2⟩ := pageDen_mem hτ hN0 hN1
  obtain ⟨e1, e2⟩ := pageDen_mem hσ hM0 hM1
  obtain ⟨c1, c2⟩ := cos_mem_of_small hτ
  obtain ⟨b1, b2⟩ := cos_mem_of_small hσ
  have hd : |cos τ - cos σ| ≤ 1 / 1000 * |τ - σ| := abs_cos_sub_le_of_small hσ hτ
  have he : pageSlope τ N - pageSlope σ M =
      ((1 - N) * (1 + M) - (1 - M) * (1 + N) + (1 - N) * (1 - M) * (cos σ - cos τ)) /
        (pageDen τ N * pageDen σ M) := by
    rw [pageSlope, pageSlope, div_sub_div _ _ (by linarith) (by linarith)]
    unfold pageDen
    ring
  rw [he, abs_div, abs_of_pos (mul_pos (by linarith : 0 < pageDen τ N)
    (by linarith : 0 < pageDen σ M)), div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hp : 399 / 100 ≤ pageDen τ N * pageDen σ M := by nlinarith
  have h3 : (1 - N) * (1 - M) ≤ 1 := by nlinarith
  calc |(1 - N) * (1 + M) - (1 - M) * (1 + N) + (1 - N) * (1 - M) * (cos σ - cos τ)|
      ≤ |(1 - N) * (1 + M) - (1 - M) * (1 + N)| + |(1 - N) * (1 - M) * (cos σ - cos τ)| :=
        abs_add_le _ _
    _ ≤ 2 * |N - M| + 1 / 1000 * |τ - σ| := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [show (1 - N) * (1 + M) - (1 - M) * (1 + N) = -(2 * (N - M)) by ring, abs_neg,
            abs_mul, abs_two]
        · rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by linarith) :
            0 ≤ (1 - N) * (1 - M)), abs_sub_comm (cos σ)]
          exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans hd
    _ ≤ (|N - M| + 1 / 1000 * |τ - σ|) * (pageDen τ N * pageDen σ M) := by
        nlinarith [abs_nonneg (N - M), abs_nonneg (τ - σ)]

/-- The height grows with the angle, less a little times the change of the radius. -/
theorem pageHeight_sub_ge (hσ : |σ| ≤ 1 / 1000) (hτ : |τ| ≤ 1 / 1000) (hM0 : 1 / 4 ≤ M)
    (hM1 : M ≤ 1 / 3) (hN0 : 1 / 4 ≤ N) (hN1 : N ≤ 1 / 3) (h : σ ≤ τ) :
    329 / 1000 * (τ - σ) - 1 / 1000 * |N - M| ≤
      pageSlope τ N * sin τ - pageSlope σ M * sin σ := by
  have hs := sin_sub_ge hσ hτ h
  have h1 := mul_le_mul (pageSlope_mem hτ hN0 hN1).1 hs (by linarith)
    (le_trans (by norm_num) (pageSlope_mem hτ hN0 hN1).1)
  have h2 : |(pageSlope τ N - pageSlope σ M) * sin σ| ≤
      (|N - M| + 1 / 1000 * |τ - σ|) * (1 / 1000) := by
    rw [abs_mul]
    exact mul_le_mul (abs_pageSlope_sub_le hσ hτ hM0 hM1 hN0 hN1) (abs_sin_le_of_small hσ)
      (abs_nonneg _) (by positivity)
  have e : pageSlope τ N * sin τ - pageSlope σ M * sin σ =
      pageSlope τ N * (sin τ - sin σ) + (pageSlope τ N - pageSlope σ M) * sin σ := by ring
  rw [e]
  rw [abs_of_nonneg (sub_nonneg.2 h)] at h2
  have h3 := (abs_le.1 h2).1
  nlinarith

/-- The height and the flat height combined determine the angle up to the change of the radius. -/
theorem abs_sub_le_of_height_eq {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hσ : |σ| ≤ 1 / 1000)
    (hτ : |τ| ≤ 1 / 1000) (hM0 : 1 / 4 ≤ M) (hM1 : M ≤ 1 / 3) (hN0 : 1 / 4 ≤ N) (hN1 : N ≤ 1 / 3)
    {κ : ℝ} (hκ : 329 / 1000 ≤ κ)
    (heq : (1 - u) * (pageSlope σ M * sin σ) + u * (κ * σ) =
      (1 - u) * (pageSlope τ N * sin τ) + u * (κ * τ)) :
    |τ - σ| ≤ 1 / 300 * |N - M| := by
  obtain ⟨hu0, hu1⟩ := hu
  rcases le_total σ τ with h | h
  · have h1 := mul_le_mul_of_nonneg_left (pageHeight_sub_ge hσ hτ hM0 hM1 hN0 hN1 h)
      (sub_nonneg.2 hu1)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 h)) hu0
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    nlinarith [abs_nonneg (N - M), mul_nonneg hu0 (abs_nonneg (N - M))]
  · have h1 := mul_le_mul_of_nonneg_left (pageHeight_sub_ge hτ hσ hN0 hN1 hM0 hM1 h)
      (sub_nonneg.2 hu1)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 h)) hu0
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    rw [abs_sub_comm M N] at h1
    nlinarith [abs_nonneg (N - M), mul_nonneg hu0 (abs_nonneg (N - M))]

/-- The horizontal stretch of a combination changes little. -/
theorem abs_stretch_sub_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hσ : |σ| ≤ 1 / 1000)
    (hτ : |τ| ≤ 1 / 1000) (hM0 : 1 / 4 ≤ M) (hM1 : M ≤ 1 / 3) (hN0 : 1 / 4 ≤ N) (hN1 : N ≤ 1 / 3) :
    |((1 - u) * (2 / pageDen σ M) + u) - ((1 - u) * (2 / pageDen τ N) + u)| ≤
      1 / 1000 * |τ - σ| + 1 / 1000000 * |N - M| := by
  obtain ⟨c1, c2⟩ := cos_mem_of_small hσ
  have hd := abs_cos_sub_le_of_small hσ hτ
  obtain ⟨d1, d2⟩ := pageDen_mem hσ hM0 hM1
  obtain ⟨e1, e2⟩ := pageDen_mem hτ hN0 hN1
  have hpos : 0 < pageDen σ M * pageDen τ N := mul_pos (by linarith) (by linarith)
  have hd4 : |pageDen τ N - pageDen σ M| ≤ 1 / 1000 * |τ - σ| + 1 / 2000000 * |N - M| := by
    rw [show pageDen τ N - pageDen σ M = (1 - N) * (cos τ - cos σ) + (N - M) * (1 - cos σ) by
      unfold pageDen; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - N)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd
    · rw [abs_mul, mul_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - cos σ)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [show (1 - u) * (2 / pageDen σ M) + u - ((1 - u) * (2 / pageDen τ N) + u) =
      (1 - u) * (2 * (pageDen τ N - pageDen σ M) / (pageDen σ M * pageDen τ N)) by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    field_simp
    ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans ?_
  rw [abs_div, abs_mul, abs_two, abs_of_pos hpos, div_le_iff₀ hpos]
  have hp : 399 / 100 ≤ pageDen σ M * pageDen τ N :=
    le_trans (by norm_num) (mul_le_mul d1 e1 (by norm_num) (by linarith))
  have h1 := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 1 / 1000 * |τ - σ| + 1 / 1000000 * |N - M|)
  linarith [abs_nonneg (τ - σ), abs_nonneg (N - M)]

/-- **Combinations of the page map and the flat map are injective** for small angles over the
annulus. -/
theorem eq_of_segment_pagePoint {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ}
    (hκ : 329 / 1000 ≤ κ) {h k : ℂ} (hσ : |σ| ≤ 1 / 1000) (hτ : |τ| ≤ 1 / 1000)
    (hh : ‖h‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) (hk : ‖k‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 3))
    (heq : (1 - u) • pagePoint σ h + u • levelPoint h (κ * σ) =
      (1 - u) • pagePoint τ k + u • levelPoint k (κ * τ)) :
    σ = τ ∧ h = k := by
  obtain ⟨hu0, hu1⟩ := hu
  have e0 := congrArg (fun p : R3 => p 0) heq
  have e1 := congrArg (fun p : R3 => p 1) heq
  have e2 := congrArg (fun p : R3 => p 2) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, levelPoint_zero, levelPoint_one,
    levelPoint_two, pagePoint_two, (pagePoint_horiz _ _).1, (pagePoint_horiz _ _).2] at e0 e1 e2
  obtain ⟨dh1, dh2⟩ := pageDen_mem hσ hh.1 hh.2
  obtain ⟨dk1, dk2⟩ := pageDen_mem hτ hk.1 hk.2
  set G := (1 - u) * (2 / pageDen σ (‖h‖ ^ 2)) + u with hG
  set G' := (1 - u) * (2 / pageDen τ (‖k‖ ^ 2)) + u with hG'
  have hG1 : 1 ≤ G := by
    have : 1 ≤ 2 / pageDen σ (‖h‖ ^ 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hG]
    nlinarith
  have hG'1 : 1 ≤ G' := by
    have : 1 ≤ 2 / pageDen τ (‖k‖ ^ 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hG']
    nlinarith
  have hGh : G • h = G' • k := by
    apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, hG, hG'] <;>
      linarith
  have hn : G * ‖h‖ = G' * ‖k‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) hGh
    simpa [norm_smul, abs_of_pos (by linarith : 0 < G), abs_of_pos (by linarith : 0 < G')] using this
  have hh0 : 1 / 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h, hh.1]
  have hh1 : ‖h‖ ≤ 3 / 5 := by nlinarith [norm_nonneg h, hh.2]
  have hk0 : 1 / 2 ≤ ‖k‖ := by nlinarith [norm_nonneg k, hk.1]
  have hk1 : ‖k‖ ≤ 3 / 5 := by nlinarith [norm_nonneg k, hk.2]
  have hτσ := abs_sub_le_of_height_eq ⟨hu0, hu1⟩ hσ hτ hh.1 hh.2 hk.1 hk.2 hκ e2
  -- the factors differ little
  have hGd : |G - G'| ≤ 1 / 1000 * |τ - σ| + 1 / 1000000 * |‖k‖ ^ 2 - ‖h‖ ^ 2| :=
    abs_stretch_sub_le ⟨hu0, hu1⟩ hσ hτ hh.1 hh.2 hk.1 hk.2
  have hsq : |‖k‖ ^ 2 - ‖h‖ ^ 2| ≤ 2 * |‖k‖ - ‖h‖| := by
    rw [show ‖k‖ ^ 2 - ‖h‖ ^ 2 = (‖k‖ + ‖h‖) * (‖k‖ - ‖h‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖k‖ + ‖h‖)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hnd : |‖k‖ - ‖h‖| ≤ |G - G'| := by
    have e : G' * (‖k‖ - ‖h‖) = (G - G') * ‖h‖ := by linarith
    have := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < G'),
      abs_of_nonneg (norm_nonneg h)] at this
    have h1 := mul_le_mul_of_nonneg_right hG'1 (abs_nonneg (‖k‖ - ‖h‖))
    have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖h‖ ≤ 1) (abs_nonneg (G - G'))
    linarith
  have h0 : ‖k‖ - ‖h‖ = 0 := abs_eq_zero.1 (le_antisymm
    (by linarith [abs_nonneg (‖k‖ - ‖h‖)]) (abs_nonneg _))
  have hkh : ‖k‖ = ‖h‖ := by linarith
  have hστ : σ = τ := by
    rw [hkh, sub_self, abs_zero, mul_zero] at hτσ
    linarith [abs_nonpos_iff.1 hτσ]
  refine ⟨hστ, ?_⟩
  have hGG : G = G' := by rw [hG, hG', hστ, hkh]
  rw [hGG] at hGh
  exact smul_right_injective ℂ (by linarith : G' ≠ 0) hGh

end Kirby.DualHandles
