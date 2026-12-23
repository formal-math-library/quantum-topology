/-
The cap above a standing 1-handle becomes round.
-/
import Canon.Lemmas.Manifold.ZeroSetFamily
import Canon.Lemmas.FurtherNotions.KirbyErase.CupGraph
import Canon.Lemmas.FurtherNotions.KirbyErase.PageCoordinates

/-!
# The cap as a circle

In the coordinates of the page through a standing 1-handle the innermost legs and the cap between
them are a closed curve round `0`, which every ray from `0` crosses once.  A diffeomorphism with
support near the cap turns it into a circle.

## Main results

* `FurtherNotions.KirbyErase.exists_roundCap`: the diffeomorphism.
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyErase

variable {a : ℝ} {z : ℂ}

/-- The quotient of the identity by `flare` is monotone. -/
theorem monotone_div_flare : Monotone fun u : ℝ => u / flare u := fun u w h => by
  obtain hu | hu := le_or_gt 0 u
  · exact (div_le_div_iff₀ (flare_pos u) (flare_pos w)).2 (mul_flare_le hu h)
  · obtain hw | hw := le_or_gt 0 w
    · exact (div_nonpos_of_nonpos_of_nonneg hu.le (flare_pos u).le).trans
        (div_nonneg hw (flare_pos w).le)
    · simpa [flare_of_nonpos hu.le, flare_of_nonpos hw.le] using h

/-- The quotient of the identity by `flare` is smooth. -/
theorem contDiff_div_flare : ContDiff ℝ ∞ fun u : ℝ => u / flare u :=
  contDiff_id.div contDiff_flare fun u => (flare_pos u).ne'

/-- A function that is negative inside the cap of half width `a` and positive outside. -/
def capFun (a : ℝ) (z : ℂ) : ℝ :=
  pageDistance z ^ 2 - a ^ 2 *
    ((13 / 4 - pageHeight (1 / 16) z) / flare (13 / 4 - pageHeight (1 / 16) z))

/-- The square distance from the middle of the handle is smooth away from `0`. -/
theorem contDiffAt_sq_pageDistance (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => pageDistance z ^ 2) z := by
  have e : (fun z => pageDistance z ^ 2) = fun z : ℂ => (‖z‖ - z.im) / 2 := funext sq_pageDistance
  rw [e]
  exact ((contDiffAt_norm ℝ hz).sub Complex.imCLM.contDiff.contDiffAt).div_const 2

/-- The function of the cap is smooth away from `0`. -/
theorem contDiffAt_capFun (a : ℝ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (capFun a) z := by
  obtain hH | hH := (pageHeight_nonneg (by norm_num : (0 : ℝ) < 1 / 16) z).eq_or_lt
  · have h1 : ∀ᶠ y in 𝓝 z, pageHeight (1 / 16) y < 9 / 4 :=
      (continuous_pageHeight _).continuousAt.eventually (gt_mem_nhds (by rw [← hH]; norm_num))
    refine ContDiffAt.congr_of_eventuallyEq
      ((contDiffAt_sq_pageDistance hz).sub (contDiffAt_const (c := a ^ 2))) (h1.mono fun y hy => ?_)
    rw [capFun, flare_of_one_le (by linarith), div_self (by linarith), mul_one]
  · exact (contDiffAt_sq_pageDistance hz).sub (contDiffAt_const.mul
      (contDiff_div_flare.contDiffAt.comp z (contDiffAt_const.sub
        (contDiffAt_pageHeight (by norm_num) hH))))

/-- The square distance from the middle of the handle is homogeneous of degree one. -/
theorem sq_pageDistance_smul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    pageDistance (c • z) ^ 2 = c * pageDistance z ^ 2 := by
  rw [sq_pageDistance, sq_pageDistance, norm_smul, Real.norm_of_nonneg hc, Complex.smul_im,
    smul_eq_mul]
  ring

/-- The height is homogeneous of degree one half. -/
theorem pageHeight_smul {c : ℝ} (hc : 0 ≤ c) (η : ℝ) (z : ℂ) :
    pageHeight η (c • z) = √c * pageHeight η z := by
  rw [pageHeight, pageHeight, norm_smul, Real.norm_of_nonneg hc, Complex.smul_im, smul_eq_mul,
    ← mul_add, mul_div_assoc, Real.sqrt_mul hc, mul_div_assoc]

/-- The quotient of the identity by `flare` has the derivative `1` at `0`. -/
theorem deriv_div_flare_zero : deriv (fun u : ℝ => u / flare u) 0 = 1 := by
  have h1 : HasDerivWithinAt (fun u : ℝ => u / flare u) (deriv (fun u : ℝ => u / flare u) 0)
      (Iic 0) 0 :=
    (contDiff_div_flare.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u : ℝ => u / flare u) 1 (Iic 0) 0 :=
    (hasDerivWithinAt_id 0 (Iic 0)).congr (fun u hu => by rw [flare_of_nonpos hu, div_one]; rfl)
      (by rw [zero_div]; rfl)
  exact (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _ h1 h2

/-- The function grows along the rays from `0`. -/
theorem fderiv_capFun (ha : 0 < a) (hz : z ≠ 0) :
    0 ≤ fderiv ℝ (capFun a) z z ∧ (capFun a z = 0 → 0 < fderiv ℝ (capFun a) z z) := by
  set X := pageDistance z
  set H := pageHeight (1 / 16) z
  set D := deriv (fun u : ℝ => u / flare u) (13 / 4 - H)
  have hD : 0 ≤ D := monotone_div_flare.deriv_nonneg
  have hH : 0 ≤ H := pageHeight_nonneg (by norm_num) z
  have h1 : HasDerivAt (fun c : ℝ => capFun a (c • z)) (fderiv ℝ (capFun a) z z) 1 := by
    have h2 : HasDerivAt (fun c : ℝ => c • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have h3 : HasFDerivAt (capFun a) (fderiv ℝ (capFun a) z) ((1 : ℝ) • z) := by
      rw [one_smul]
      exact ((contDiffAt_capFun a hz).differentiableAt (by simp)).hasFDerivAt
    exact h3.comp_hasDerivAt 1 h2
  have h2 : HasDerivAt (fun c : ℝ => c * X ^ 2 - a ^ 2 *
      ((13 / 4 - √c * H) / flare (13 / 4 - √c * H))) (X ^ 2 + a ^ 2 * (D * (H / 2))) 1 := by
    have h4 : HasDerivAt (fun c : ℝ => 13 / 4 - √c * H) (-(1 / 2 * H)) 1 := by
      simpa using ((Real.hasDerivAt_sqrt one_ne_zero).mul_const H).const_sub (13 / 4)
    have h5 : HasDerivAt (fun u : ℝ => u / flare u) D (13 / 4 - √1 * H) := by
      rw [Real.sqrt_one, one_mul]
      exact (contDiff_div_flare.differentiable (by simp) _).hasDerivAt
    have h6 := ((hasDerivAt_id (1 : ℝ)).mul_const (X ^ 2)).sub ((h5.comp 1 h4).const_mul (a ^ 2))
    refine h6.congr_deriv ?_
    ring
  have h3 : fderiv ℝ (capFun a) z z = X ^ 2 + a ^ 2 * (D * (H / 2)) := by
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds one_pos] with c hc
    rw [capFun, sq_pageDistance_smul hc.le, pageHeight_smul hc.le]
  rw [h3]
  refine ⟨by positivity, fun h0 => ?_⟩
  obtain hX | hX := (pageDistance_nonneg z).lt_or_eq
  · have : 0 < X := hX
    positivity
  · have h4 : (13 / 4 - H) / flare (13 / 4 - H) = 0 := by
      rw [capFun, ← hX] at h0
      have : a ^ 2 * ((13 / 4 - H) / flare (13 / 4 - H)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have h5 : 13 / 4 - H = 0 := (div_eq_zero_iff.1 h4).resolve_right (flare_pos _).ne'
    have h6 : D = 1 := by
      rw [← deriv_div_flare_zero, ← h5]
    have h7 : H = 13 / 4 := by linarith
    rw [h6, h7]
    positivity

/-- The function of the cap is continuous. -/
theorem continuous_capFun (a : ℝ) : Continuous (capFun a) :=
  (continuous_pageDistance.pow 2).sub (continuous_const.mul
    (contDiff_div_flare.continuous.comp (continuous_const.sub (continuous_pageHeight _))))

/-- Near `0` the function is negative. -/
theorem capFun_neg (ha : 5 / 16 < a) (hz : ‖z‖ ≤ 1 / 64) : capFun a z < 0 := by
  have h1 := sq_pageDistance z
  have h2 := sq_pageHeight (η := 1 / 16) (by norm_num) z
  have h3 := abs_le.1 (Complex.abs_im_le_norm z)
  have h4 := pageHeight_nonneg (η := 1 / 16) (by norm_num) z
  have h5 : pageHeight (1 / 16) z ≤ 2 := by nlinarith
  rw [capFun, flare_of_one_le (by linarith), div_self (by linarith)]
  nlinarith

/-- The points inside the cap are near `0` and not high above the handle. -/
theorem le_of_capFun_nonpos (ha : 0 < a) (hz : capFun a z ≤ 0) :
    pageDistance z ≤ a ∧ pageHeight (1 / 16) z ≤ 13 / 4 := by
  have h1 := (div_le_one (flare_pos _)).2 (le_flare (13 / 4 - pageHeight (1 / 16) z))
  have h2 : pageDistance z ^ 2 ≤ a ^ 2 *
    ((13 / 4 - pageHeight (1 / 16) z) / flare (13 / 4 - pageHeight (1 / 16) z)) := by
    rw [capFun] at hz
    linarith
  refine ⟨(pow_le_pow_iff_left₀ (pageDistance_nonneg z) ha.le two_ne_zero).1
    (h2.trans (mul_le_of_le_one_right (by positivity) h1)), ?_⟩
  by_contra! h3
  have h4 := div_neg_of_neg_of_pos (by linarith : 13 / 4 - pageHeight (1 / 16) z < 0)
    (flare_pos (13 / 4 - pageHeight (1 / 16) z))
  nlinarith [sq_nonneg (pageDistance z), pow_pos ha 2]

/-- The points between the cap and the circle of radius `5 / 64` form a compact set. -/
theorem isCompact_capFun (ha : 0 < a) :
    IsCompact {z | (5 / 64 ≤ ‖z‖ ∧ capFun a z ≤ 0) ∨ (‖z‖ ≤ 5 / 64 ∧ 0 ≤ capFun a z)} := by
  refine (isCompact_closedBall (0 : ℂ) (a ^ 2 + 1)).of_isClosed_subset ?_ ?_
  · exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le (continuous_capFun a) continuous_const)).union
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le continuous_const (continuous_capFun a)))
  · rintro z (⟨-, hz⟩ | ⟨hz, -⟩) <;> rw [mem_closedBall_zero_iff]
    · obtain ⟨h1, h2⟩ := le_of_capFun_nonpos ha hz
      have h3 := sq_pageDistance z
      have h4 := sq_pageHeight (η := 1 / 16) (by norm_num) z
      have h5 := pageHeight_nonneg (η := 1 / 16) (by norm_num) z
      have h6 := pageDistance_nonneg z
      nlinarith
    · nlinarith

/-- **The cap becomes a circle**: a diffeomorphism with support near the points between the cap and
the circle carries the circle to the cap. -/
theorem exists_roundCap (ha : 5 / 16 < a) {O : Set ℂ} (hO : IsOpen O)
    (hO' : ∀ z, (5 / 64 ≤ ‖z‖ ∧ capFun a z ≤ 0) ∨ (‖z‖ ≤ 5 / 64 ∧ 0 ≤ capFun a z) → z ∈ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ ∀ z, capFun a (Θ 1 z) = 0 ↔ ‖z‖ = 5 / 64 := by
  -- the function is changed near `0`, where it is not smooth
  let χ : ℂ → ℝ := fun z => Real.smoothTransition (2 * 64 ^ 2 * ‖z‖ ^ 2 - 1)
  let B : ℂ → ℝ := fun z => χ z * capFun a z + (χ z - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hχ1 : ∀ z, 1 / 64 ≤ ‖z‖ → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by nlinarith)
  have hB1 : ∀ z, 1 / 64 ≤ ‖z‖ → B z = capFun a z := fun z hz => by
    simp only [B, hχ1 z hz]
    ring
  have hB0 : ∀ z, ‖z‖ ≤ 1 / 64 → B z < 0 := fun z hz => by
    have h1 := capFun_neg ha hz
    have h2 : 0 ≤ χ z := Real.smoothTransition.nonneg _
    have h3 : χ z ≤ 1 := Real.smoothTransition.le_one _
    obtain h4 | h4 := h3.lt_or_eq
    · nlinarith
    · simp only [B, h4]
      linarith
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun z => by
    obtain rfl | hz := eq_or_ne z 0
    · have h1 : ∀ᶠ y : ℂ in 𝓝 0, ‖y‖ < 1 / 128 :=
        continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
      refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
      have h2 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
      simp [B, h2]
    · exact (hχ.contDiffAt.mul (contDiffAt_capFun a hz)).add (hχ.contDiffAt.sub contDiffAt_const)
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (1 - t) * (‖z‖ ^ 2 - (5 / 64) ^ 2) + t * B z = 0 →
      (1 / 64 < ‖z‖ ∧ ((5 / 64 ≤ ‖z‖ ∧ capFun a z ≤ 0) ∨ (‖z‖ ≤ 5 / 64 ∧ 0 ≤ capFun a z))) := by
    rintro t ⟨ht, ht'⟩ z hz
    have hneg : ‖z‖ < 5 / 64 → 0 ≤ B z := fun h => not_lt.1 fun h' =>
      ((convex_Iio (0 : ℝ)) (show ‖z‖ ^ 2 - (5 / 64) ^ 2 < 0 by nlinarith [norm_nonneg z]) h'
        (sub_nonneg.2 ht') ht (sub_add_cancel 1 t)).ne hz
    have hpos : 5 / 64 < ‖z‖ → B z ≤ 0 := fun h => not_lt.1 fun h' =>
      ((convex_Ioi (0 : ℝ)) (show 0 < ‖z‖ ^ 2 - (5 / 64) ^ 2 by nlinarith [norm_nonneg z]) h'
        (sub_nonneg.2 ht') ht (sub_add_cancel 1 t)).ne' hz
    obtain h | h := le_or_gt ‖z‖ (1 / 64)
    · exact absurd (hneg (by linarith)) (hB0 z h).not_ge
    rw [hB1 z h.le] at hneg hpos
    refine ⟨h, ?_⟩
    obtain h1 | h1 | h1 := lt_trichotomy ‖z‖ (5 / 64)
    · exact Or.inr ⟨h1.le, hneg h1⟩
    · exact (le_total (capFun a z) 0).imp (fun h2 => ⟨h1.ge, h2⟩) fun h2 => ⟨h1.le, h2⟩
    · exact Or.inl ⟨h1.le, hpos h1⟩
  obtain ⟨Θ, h1, h2⟩ := exists_isSupportedFamily_zeroSet
    (G := fun t z => (1 - t) * (‖z‖ ^ 2 - (5 / 64) ^ 2) + t * B z)
    (((contDiff_const.sub contDiff_fst).mul (((contDiff_norm_sq ℝ).comp contDiff_snd).sub
      contDiff_const)).add (contDiff_fst.mul (hB.comp contDiff_snd))) hO
    (isCompact_capFun (by linarith)) hO' (fun t ht z hz => Or.inl (hfix t ht z hz).2)
    (v := id) contDiff_id fun t ht z _ hz => by
      have hz' := (hfix t ht z hz).1
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have h3 : ∀ᶠ y in 𝓝 z, B y = capFun a y :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hz')).mono fun y hy => hB1 y hy.le
      have h4 := (((contDiffAt_capFun a hz0).differentiableAt (by simp)).hasFDerivAt
        |>.congr_of_eventuallyEq h3).const_mul t
      have h5 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const
        ((5 / 64) ^ 2)).const_mul (1 - t)
      have h6 : fderiv ℝ (fun z => (1 - t) * (‖z‖ ^ 2 - (5 / 64) ^ 2) + t * B z) z (id z) =
          (1 - t) * (2 * ‖z‖ ^ 2) + t * fderiv ℝ (capFun a) z z := by
        refine (DFunLike.congr_fun (h5.add h4).fderiv z).trans ?_
        simp
      obtain ⟨h7, h8⟩ := fderiv_capFun (a := a) (by linarith) hz0
      rw [h6]
      obtain h9 | h9 := ht.2.lt_or_eq
      · have := sub_pos.2 h9
        have := ht.1
        have := norm_pos_iff.2 hz0
        positivity
      · rw [h9] at hz ⊢
        have := h8 (by rw [← hB1 z hz'.le]; linarith)
        linarith
  refine ⟨Θ, h1, fun z => ?_⟩
  have h3 : B (Θ 1 z) = 0 ↔ ‖z‖ ^ 2 = (5 / 64) ^ 2 := by
    simpa [sub_eq_zero] using h2 1 ⟨zero_le_one, le_rfl⟩ z
  rw [pow_left_inj₀ (norm_nonneg z) (by norm_num) two_ne_zero] at h3
  rw [← h3]
  obtain h | h := le_or_gt ‖Θ 1 z‖ (1 / 64)
  · exact iff_of_false (capFun_neg ha h).ne (hB0 _ h).ne
  · rw [hB1 _ h.le]

end FurtherNotions.KirbyErase

end
