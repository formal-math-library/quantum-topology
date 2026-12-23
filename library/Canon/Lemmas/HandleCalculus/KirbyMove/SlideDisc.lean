/-
A disc spanning the band sum of two coplanar circles.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The boundary connected sum of two flat discs

`HandleCalculus.SlideDisc.disc` embeds the closed unit disc of `ℂ` in `ℝ³`. Its boundary runs in
the plane of height `0` along the unit circles round `(0, 0)` and `(3, 0)`, joined across the band
`|y| ≤ √3 / 2` between them; over the interior of the second circle it is lifted off the plane.
-/

open scoped ContDiff
open Real

noncomputable section

namespace HandleCalculus.SlideDisc

/-- A smooth step from `0` at `-1/4` to `1` at `0`. -/
def ease (x : ℝ) : ℝ := smoothTransition (4 * x + 1)

/-- A smooth step from `0` at `-1/8` to `1` at `1/8`. -/
def lift (x : ℝ) : ℝ := smoothTransition (4 * x + 1 / 2)

/-- A smooth function that is the identity for `x ≤ 0` and stays below `1`. -/
def lower (x : ℝ) : ℝ := x * (1 - smoothTransition (4 * x))

/-- The identity for `|x| ≤ 1/4`, with values of absolute value below `1`. -/
def middle (x : ℝ) : ℝ := x * (1 - smoothTransition (16 * x ^ 2 - 1))

/-- The contribution of the left circle. -/
def side (x : ℝ) : ℝ := (1 - ease x) * (-4 * lower x) / (1 - lower x)

/-- The square of the factor by which ordinates are stretched. -/
def stretch (x : ℝ) : ℝ :=
  side x + side (-x) + (ease x + ease (-x) - 1) * (3 / 4) / (1 - middle x ^ 2)

/-- The abscissa. -/
def absc (x : ℝ) : ℝ := 2 * x + 1 + lift x

/-- The disc. -/
def disc (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[absc w.re, w.im * √(stretch w.re), lift w.re * (1 - w.re ^ 2 - w.im ^ 2)]

theorem ease_left {x : ℝ} (h : x ≤ -1 / 4) : ease x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem ease_right {x : ℝ} (h : 0 ≤ x) : ease x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem lift_left {x : ℝ} (h : x ≤ -1 / 8) : lift x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem lift_right {x : ℝ} (h : 1 / 8 ≤ x) : lift x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem lower_of_nonpos {x : ℝ} (h : x ≤ 0) : lower x = x := by
  simp [lower, smoothTransition.zero_of_nonpos (show 4 * x ≤ 0 by linarith)]

theorem lower_lt_one (x : ℝ) : lower x < 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [lower_of_nonpos h]; linarith
  rcases le_or_gt (1 / 4) x with h' | h'
  · simp [lower, smoothTransition.one_of_one_le (show 1 ≤ 4 * x by linarith)]
  · have := smoothTransition.nonneg (4 * x)
    have := smoothTransition.le_one (4 * x)
    unfold lower
    nlinarith

theorem middle_of_mem {x : ℝ} (h : |x| ≤ 1 / 4) : middle x = x := by
  have h2 : x ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_abs x, abs_nonneg x]
  simp [middle, smoothTransition.zero_of_nonpos (show 16 * x ^ 2 - 1 ≤ 0 by linarith)]

theorem middle_sq_lt_one (x : ℝ) : middle x ^ 2 < 1 := by
  rcases le_or_gt (1 / 8) (x ^ 2) with h | h
  · simp [middle, smoothTransition.one_of_one_le (show 1 ≤ 16 * x ^ 2 - 1 by linarith)]
  · have h0 := smoothTransition.nonneg (16 * x ^ 2 - 1)
    have h1 := smoothTransition.le_one (16 * x ^ 2 - 1)
    have h3 : (1 - smoothTransition (16 * x ^ 2 - 1)) ^ 2 ≤ 1 := by nlinarith
    unfold middle
    rw [mul_pow]
    nlinarith [sq_nonneg x]

theorem side_right {x : ℝ} (h : 0 ≤ x) : side x = 0 := by simp [side, ease_right h]

theorem stretch_of_nonpos {x : ℝ} (h : x ≤ 0) :
    stretch x = (1 - ease x) * (-4 * x) / (1 - x) + ease x * (3 / 4) / (1 - middle x ^ 2) := by
  rw [stretch, side_right (show 0 ≤ -x by linarith), ease_right (show 0 ≤ -x by linarith), side,
    lower_of_nonpos h]
  ring

theorem stretch_neg (x : ℝ) : stretch (-x) = stretch x := by
  simp only [stretch, neg_neg, middle, neg_mul, even_two, Even.neg_pow]
  ring

theorem stretch_pos (x : ℝ) : 0 < stretch x := by
  wlog h : x ≤ 0 generalizing x
  · rw [← stretch_neg]
    exact this _ (by linarith)
  rw [stretch_of_nonpos h]
  have h1 : 0 < 1 - middle x ^ 2 := by linarith [middle_sq_lt_one x]
  rcases le_or_gt x (-1 / 4) with h' | h'
  · rw [ease_left h']
    simp only [sub_zero, one_mul, zero_mul, zero_div, add_zero]
    exact div_pos (by linarith) (by linarith)
  · have he : 0 < ease x := smoothTransition.pos_of_pos (by linarith)
    have he' : ease x ≤ 1 := smoothTransition.le_one _
    exact add_pos_of_nonneg_of_pos (div_nonneg (by nlinarith) (by linarith))
      (div_pos (by positivity) h1)

/-- The square of the ordinate on the boundary, left of the middle. -/
theorem boundary_sq_of_nonpos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : x ≤ 0) :
    (y * √(stretch x)) ^ 2 = (1 - ease x) * (1 - (2 * x + 1) ^ 2) + ease x * (3 / 4) := by
  have hy : y ^ 2 = 1 - x ^ 2 := by linarith
  rw [mul_pow, sq_sqrt (stretch_pos x).le, stretch_of_nonpos hx, hy, mul_add]
  congr 1
  · field_simp [show 1 - x ≠ 0 by linarith]
    ring
  · rcases le_or_gt x (-1 / 4) with h' | h'
    · rw [ease_left h']; ring
    · rw [middle_of_mem (abs_le.2 ⟨by linarith, by linarith⟩)]
      field_simp [show 1 - x ^ 2 ≠ 0 by nlinarith]

/-- Left of `-1/4` the boundary runs on the first circle. -/
theorem boundary_left {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : x ≤ -1 / 4) :
    absc x = 2 * x + 1 ∧ absc x ^ 2 + (y * √(stretch x)) ^ 2 = 1 := by
  have e : absc x = 2 * x + 1 := by rw [absc, lift_left (by linarith), add_zero]
  refine ⟨e, ?_⟩
  rw [e, boundary_sq_of_nonpos h (by linarith), ease_left hx]
  ring

/-- Right of `1/4` the boundary runs on the second circle. -/
theorem boundary_right {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : 1 / 4 ≤ x) :
    absc x - 3 = 2 * x - 1 ∧ (absc x - 3) ^ 2 + (y * √(stretch x)) ^ 2 = 1 := by
  have e : absc x - 3 = 2 * x - 1 := by rw [absc, lift_right (by linarith)]; ring
  obtain ⟨-, h'⟩ := boundary_left (x := -x) (y := y) (by rw [neg_sq]; exact h) (by linarith)
  rw [stretch_neg, absc, lift_left (show -x ≤ -1 / 8 by linarith)] at h'
  exact ⟨e, by rw [e]; linear_combination h'⟩

/-- In between, the boundary is inside the band and outside both circles. -/
theorem boundary_middle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : |x| < 1 / 4) :
    1 / 2 < absc x ∧ absc x < 5 / 2 ∧ (y * √(stretch x)) ^ 2 ≤ 3 / 4 ∧
      1 < absc x ^ 2 + (y * √(stretch x)) ^ 2 ∧
      1 < (absc x - 3) ^ 2 + (y * √(stretch x)) ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have l0 : 0 ≤ lift x := smoothTransition.nonneg _
  have l1 : lift x ≤ 1 := smoothTransition.le_one _
  have key : ∀ z : ℝ, z ^ 2 + y ^ 2 = 1 → -1 / 4 < z → z ≤ 0 →
      1 - (2 * z + 1) ^ 2 < (y * √(stretch z)) ^ 2 ∧ (y * √(stretch z)) ^ 2 ≤ 3 / 4 ∧
        0 < (y * √(stretch z)) ^ 2 := fun z hz hz1 hz2 => by
    rw [boundary_sq_of_nonpos hz hz2]
    have e1 : ease z ≤ 1 := smoothTransition.le_one _
    have e0 : 0 < ease z := smoothTransition.pos_of_pos (by linarith)
    have h34 : 1 - (2 * z + 1) ^ 2 < 3 / 4 := by nlinarith
    have h0 : 0 ≤ 1 - (2 * z + 1) ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  refine ⟨by unfold absc; linarith, by unfold absc; linarith, ?_⟩
  rcases le_or_gt x 0 with hs | hs
  · obtain ⟨k1, k2, k3⟩ := key x h (by linarith) hs
    refine ⟨k2, ?_, ?_⟩
    · have : (2 * x + 1) ^ 2 ≤ absc x ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by unfold absc; linarith) 2
      linarith
    · have : 1 ≤ (absc x - 3) ^ 2 := by
        have h3 : 1 ≤ 3 - absc x := by unfold absc; linarith
        nlinarith
      linarith
  · obtain ⟨k1, k2, k3⟩ := key (-x) (by rw [neg_sq]; exact h) (by linarith) (by linarith)
    rw [stretch_neg] at k1 k2 k3
    refine ⟨k2, ?_, ?_⟩
    · have : 1 ≤ absc x ^ 2 := one_le_pow₀ (by unfold absc; linarith)
      linarith
    · have h3 : 1 - 2 * x ≤ 3 - absc x := by unfold absc; linarith
      have : (2 * -x + 1) ^ 2 ≤ (absc x - 3) ^ 2 := by nlinarith
      linarith

theorem strictMono_absc : StrictMono absc := fun a b h => by
  have := smoothTransition.monotone (show 4 * a + 1 / 2 ≤ 4 * b + 1 / 2 by linarith)
  unfold absc lift
  linarith

theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_absc : ContDiff ℝ ∞ absc :=
  ((contDiff_const.mul contDiff_id).add contDiff_const).add contDiff_lift

theorem contDiff_stretch : ContDiff ℝ ∞ stretch := by
  have h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => smoothTransition (f x) :=
    fun f hf => smoothTransition.contDiff.comp hf
  have he : ContDiff ℝ ∞ ease := h _ (by fun_prop)
  have hl : ContDiff ℝ ∞ lower := contDiff_id.mul (contDiff_const.sub (h _ (by fun_prop)))
  have hm : ContDiff ℝ ∞ middle := contDiff_id.mul (contDiff_const.sub (h _ (by fun_prop)))
  have hs : ContDiff ℝ ∞ side :=
    ((contDiff_const.sub he).mul (contDiff_const.mul hl)).div (contDiff_const.sub hl)
      fun x => by linarith [lower_lt_one x]
  exact (hs.add (hs.comp contDiff_neg)).add
    ((((he.add (he.comp contDiff_neg)).sub contDiff_const).mul contDiff_const).div
      (contDiff_const.sub (hm.pow 2)) fun x => by linarith [middle_sq_lt_one x])

theorem contDiff_disc : ContDiff ℝ ∞ disc := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_absc.comp hre
  · exact him.mul ((contDiff_stretch.sqrt fun x => (stretch_pos x).ne').comp hre)
  · exact (contDiff_lift.comp hre).mul ((contDiff_const.sub (hre.pow 2)).sub (him.pow 2))

theorem disc_injective : Function.Injective disc := fun v w h => by
  have h0 : absc v.re = absc w.re := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : v.im * √(stretch v.re) = w.im * √(stretch w.re) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have e := strictMono_absc.injective h0
  rw [e] at h1
  exact Complex.ext e (mul_right_cancel₀ (sqrt_pos.2 (stretch_pos _)).ne' h1)

theorem fderiv_disc_injective (w : ℂ) : Function.Injective (fderiv ℝ disc w) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd : HasFDerivAt disc (fderiv ℝ disc w) w :=
    (contDiff_disc.differentiable (by simp) w).hasFDerivAt
  have ha : HasFDerivAt (fun z : ℂ => absc z.re)
      ((deriv absc w.re) • Complex.reCLM) w :=
    (contDiff_absc.differentiable (by simp) w.re).hasDerivAt.comp_hasFDerivAt w
      Complex.reCLM.hasFDerivAt
  have hs : HasFDerivAt (fun z : ℂ => √(stretch z.re))
      ((deriv (fun x => √(stretch x)) w.re) • Complex.reCLM) w :=
    ((contDiff_stretch.sqrt fun x => (stretch_pos x).ne').differentiable (by simp)
      w.re).hasDerivAt.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  have hb : HasFDerivAt (fun z : ℂ => z.im * √(stretch z.re))
      (w.im • ((deriv (fun x => √(stretch x)) w.re) • Complex.reCLM) +
        √(stretch w.re) • Complex.imCLM) w := Complex.imCLM.hasFDerivAt.mul hs
  have c : ∀ i : Fin 3, HasFDerivAt (fun z => disc z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ disc w)) w := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w hd
  have e0 := DFunLike.congr_fun ((c 0).unique ha) v
  have e1 := DFunLike.congr_fun ((c 1).unique hb) v
  simp [hv] at e0 e1
  have hpos : 0 < deriv absc w.re := by
    have hl : 0 ≤ deriv lift w.re := (smoothTransition.monotone.comp
      (fun a b h => by linarith : Monotone fun x : ℝ => 4 * x + 1 / 2)).deriv_nonneg
    have : deriv absc w.re = 2 + deriv lift w.re :=
      ((((hasDerivAt_id w.re).const_mul (2 : ℝ)).add_const 1).add
        (contDiff_lift.differentiable (by simp) w.re).hasDerivAt).deriv.trans (by ring)
    linarith
  rcases e0 with e0 | e0
  · exact absurd e0 hpos.ne'
  rw [e0] at e1
  simp at e1
  refine Complex.ext e0 ?_
  rcases e1 with e1 | e1
  · exact absurd e1 (sqrt_pos.2 (stretch_pos _)).ne'
  · exact e1

end HandleCalculus.SlideDisc
