/-
The Borromean rings isotopic to three graphs over the angle about the diagonal axis.
-/
import Canon.Knot.BorromeanLink
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Borromean rings as graphs over the angle

Stereographic projection sends the Borromean rings to three star-shaped ovals in the coordinate
planes of space. Each winds once about the diagonal. A radial deformation in its plane, a change
of parameter and a linear change of coordinates turn the ovals into three graphs over the angle
`t` about the vertical axis, with the distances `4 + (4/√3) sin 2α` and the heights
`-(4 + (4/√3) sin 2α) cos α`, where `α = t - 2πi/3`.

## Main results

* `Knot.borromeanGraph`: the three graphs.
* `Knot.isBorromeanRings_borromeanGraph`: they form the Borromean rings.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

/-! ### The planes and the change of coordinates -/

/-- The point with coordinates `a`, `b` in the plane of the coordinates `i + 1`, `i + 2`. -/
def planePoint : Fin 3 → ℝ → ℝ → Fin 3 → ℝ
  | 0, a, b => ![0, a, b]
  | 1, a, b => ![b, 0, a]
  | 2, a, b => ![a, b, 0]

/-- The path from the identity to the coordinates in which the diagonal is vertical. -/
def diagonalCoord (u : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 - u) * v 0 + u * (2 * v 0 - v 1 - v 2), (1 - u) * v 1 + u * (√3 * (v 1 - v 2)),
    (1 - u) * v 2 + u * (v 0 + v 1 + v 2)]

theorem diagonalCoord_sub (u : ℝ) (v w : Fin 3 → ℝ) :
    diagonalCoord u (v - w) = diagonalCoord u v - diagonalCoord u w := by
  ext k
  fin_cases k <;> simp [diagonalCoord] <;> ring

/-- The change of coordinates is positive, hence injective. -/
theorem eq_zero_of_diagonalCoord {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {v : Fin 3 → ℝ}
    (h : diagonalCoord u v = 0) : v = 0 := by
  have h0 : (1 - u) * v 0 + u * (2 * v 0 - v 1 - v 2) = 0 := congrFun h 0
  have h1 : (1 - u) * v 1 + u * (√3 * (v 1 - v 2)) = 0 := congrFun h 1
  have h2 : (1 - u) * v 2 + u * (v 0 + v 1 + v 2) = 0 := congrFun h 2
  have hs : 3 / 2 ≤ √3 ∧ √3 ≤ 2 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have hsum : (1 - u) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
      u * (2 * v 0 ^ 2 - v 0 * v 1 + √3 * v 1 ^ 2 - (√3 - 1) * (v 1 * v 2) + v 2 ^ 2) = 0 := by
    linear_combination v 0 * h0 + v 1 * h1 + v 2 * h2
  have hq : (1 / 8) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤
      2 * v 0 ^ 2 - v 0 * v 1 + √3 * v 1 ^ 2 - (√3 - 1) * (v 1 * v 2) + v 2 ^ 2 := by
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 1 + v 2), sq_nonneg (v 0),
      sq_nonneg (v 1), sq_nonneg (v 2)]
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hq hu.1, sq_nonneg (v 0), sq_nonneg (v 1),
      sq_nonneg (v 2), hu.2]
  ext k
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem diagonalCoord_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (diagonalCoord u) := fun v w h =>
  sub_eq_zero.1 (eq_zero_of_diagonalCoord hu (by rw [diagonalCoord_sub, h, sub_self]))

/-- A point of a plane is a combination of its two unit points. -/
theorem diagonalCoord_planePoint (u : ℝ) (i : Fin 3) (a b : ℝ) (k : Fin 3) :
    diagonalCoord u (planePoint i a b) k =
      a * diagonalCoord u (planePoint i 1 0) k + b * diagonalCoord u (planePoint i 0 1) k := by
  fin_cases i <;> fin_cases k <;> simp [diagonalCoord, planePoint] <;> ring

theorem planePoint_injective (i : Fin 3) {a b c d : ℝ} (h : planePoint i a b = planePoint i c d) :
    a = c ∧ b = d := by
  fin_cases i
  · exact ⟨congrFun h 1, congrFun h 2⟩
  · exact ⟨congrFun h 2, congrFun h 0⟩
  · exact ⟨congrFun h 0, congrFun h 1⟩

/-! ### The ovals -/

/-- The factor by which a vector of a plane is moved to the oval of the time `u`. -/
def ovalScale (u x y : ℝ) : ℝ :=
  (1 - u) * √((x ^ 2 + 2 * y ^ 2) / ((2 * x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2))) +
    u * ((x ^ 2 - 2 * x * y + 3 * y ^ 2) / ((x ^ 2 - x * y + y ^ 2) * √(x ^ 2 - x * y + y ^ 2)))

theorem sq_pos_of_ne {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + 2 * y ^ 2 ∧ 0 < 2 * x ^ 2 + y ^ 2 ∧ 0 < x ^ 2 + y ^ 2 ∧
      0 < x ^ 2 - x * y + y ^ 2 ∧ 0 < x ^ 2 - 2 * x * y + 3 * y ^ 2 := by
  have hp : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  refine ⟨?_, ?_, hp, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y), sq_nonneg (x - 2 * y)]

theorem ovalScale_pos {u x y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < ovalScale u x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sq_pos_of_ne h
  rcases eq_or_lt_of_le hu.1 with rfl | hu'
  · simp only [ovalScale, sub_zero, one_mul, zero_mul, add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (Real.sqrt_nonneg _))
      (mul_pos hu' (by positivity))

/-- The ovals reach further along the second axis of their plane than along the first. -/
theorem sq_ovalScale_axis_lt {u x y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    (ovalScale u x 0 * x) ^ 2 < (ovalScale u 0 y * y) ^ 2 := by
  have ex : ovalScale u x 0 * |x| = (1 - u) * √(1 / 2) + u := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hax : |x| ≠ 0 := abs_ne_zero.2 hx
    have e : (x ^ 2 + 2 * (0 : ℝ) ^ 2) / ((2 * x ^ 2 + (0 : ℝ) ^ 2) * (x ^ 2 + (0 : ℝ) ^ 2)) =
        1 / 2 / |x| ^ 2 := by rw [hx2]; field_simp; ring
    rw [ovalScale, e, Real.sqrt_div (by norm_num), Real.sqrt_sq (abs_nonneg x),
      show x ^ 2 - x * 0 + 0 ^ 2 = |x| ^ 2 by rw [← hx2]; ring, Real.sqrt_sq (abs_nonneg x),
      show x ^ 2 - 2 * x * 0 + 3 * 0 ^ 2 = |x| ^ 2 by rw [← hx2]; ring]
    field_simp
  have ey : ovalScale u 0 y * |y| = (1 - u) * √2 + u * 3 := by
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hay : |y| ≠ 0 := abs_ne_zero.2 hy
    have e : ((0 : ℝ) ^ 2 + 2 * y ^ 2) / ((2 * (0 : ℝ) ^ 2 + y ^ 2) * ((0 : ℝ) ^ 2 + y ^ 2)) =
        2 / |y| ^ 2 := by rw [hy2]; field_simp; ring
    rw [ovalScale, e, Real.sqrt_div (by norm_num), Real.sqrt_sq (abs_nonneg y),
      show 0 ^ 2 - 0 * y + y ^ 2 = |y| ^ 2 by rw [← hy2]; ring, Real.sqrt_sq (abs_nonneg y),
      show 0 ^ 2 - 2 * 0 * y + 3 * y ^ 2 = 3 * |y| ^ 2 by rw [← hy2]; ring]
    field_simp
  rw [mul_pow, mul_pow, ← sq_abs x, ← sq_abs y, ← mul_pow, ← mul_pow, ex, ey]
  have h12 : √(1 / 2) < √2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs := Real.sqrt_nonneg (1 / 2 : ℝ)
  refine pow_lt_pow_left₀ ?_ (by nlinarith [hu.1, hu.2]) (by norm_num)
  rcases eq_or_lt_of_le hu.1 with rfl | hu'
  · simpa using h12
  · nlinarith [hu.2, mul_le_mul_of_nonneg_left h12.le (sub_nonneg.2 hu.2)]

/-- The first coordinate of the moving direction. -/
def directionFst (u τ : ℝ) : ℝ := (1 + u / 2) * cos τ + u * (√3 / 2) * sin τ

/-- The second coordinate of the moving direction. -/
def directionSnd (u τ : ℝ) : ℝ := (1 - u + u * √3) * sin τ

theorem direction_coeff_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + u / 2 ∧ 0 < 1 - u + u * √3 := by
  have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  exact ⟨by linarith [hu.1], by nlinarith [hu.1, mul_le_mul_of_nonneg_left h1 hu.1]⟩

theorem direction_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    directionFst u τ ≠ 0 ∨ directionSnd u τ ≠ 0 := by
  obtain ⟨ha, he⟩ := direction_coeff_pos hu
  by_contra h
  push Not at h
  have hs : sin τ = 0 := (mul_eq_zero.1 h.2).resolve_left he.ne'
  have hc := h.1
  rw [directionFst, hs, mul_zero, add_zero] at hc
  have hc' : cos τ = 0 := (mul_eq_zero.1 hc).resolve_left ha.ne'
  simpa [hs, hc'] using sin_sq_add_cos_sq τ

/-- The parameter on the oval `i` of the time `u` at the parameter `t` of the curve. -/
def ovalParam (u : ℝ) (i : Fin 3) (t : ℝ) : ℝ := t - u * (2 * π * ((i : ℕ) + 1) / 3)

/-- The first coordinate in its plane of the oval `i` of the time `u`. -/
def ovalFst (u : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  ovalScale u (directionFst u (ovalParam u i t)) (directionSnd u (ovalParam u i t)) *
    directionFst u (ovalParam u i t)

/-- The second coordinate in its plane of the oval `i` of the time `u`. -/
def ovalSnd (u : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  ovalScale u (directionFst u (ovalParam u i t)) (directionSnd u (ovalParam u i t)) *
    directionSnd u (ovalParam u i t)

/-- The oval `i` of the time `u` in space. -/
def linkedOval (u : ℝ) (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[diagonalCoord u (planePoint i (ovalFst u i t) (ovalSnd u i t)) 0,
    diagonalCoord u (planePoint i (ovalFst u i t) (ovalSnd u i t)) 1,
    diagonalCoord u (planePoint i (ovalFst u i t) (ovalSnd u i t)) 2]

theorem linkedOval_apply (u : ℝ) (i : Fin 3) (t : ℝ) (k : Fin 3) :
    linkedOval u i t k = diagonalCoord u (planePoint i (ovalFst u i t) (ovalSnd u i t)) k := by
  fin_cases k <;> rfl

/-- The scale is smooth away from the origin of the plane. -/
theorem contDiff_ovalScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hne : ∀ p, g p ≠ 0 ∨ h p ≠ 0) : ContDiff ℝ ∞ fun p => ovalScale (f p) (g p) (h p) := by
  have hp := fun p => sq_pos_of_ne (hne p)
  unfold ovalScale
  refine ((contDiff_const.sub hf).mul (ContDiff.sqrt ?_ fun p => ?_)).add (hf.mul ?_)
  · exact ((hg.pow 2).add (contDiff_const.mul (hh.pow 2))).div
      (((contDiff_const.mul (hg.pow 2)).add (hh.pow 2)).mul ((hg.pow 2).add (hh.pow 2)))
      fun p => (mul_pos (hp p).2.1 (hp p).2.2.1).ne'
  · exact (div_pos (hp p).1 (mul_pos (hp p).2.1 (hp p).2.2.1)).ne'
  · exact (((hg.pow 2).sub ((contDiff_const.mul hg).mul hh)).add
      (contDiff_const.mul (hh.pow 2))).div
      ((((hg.pow 2).sub (hg.mul hh)).add (hh.pow 2)).mul
        ((((hg.pow 2).sub (hg.mul hh)).add (hh.pow 2)).sqrt fun p => (hp p).2.2.2.1.ne'))
      fun p => (mul_pos (hp p).2.2.2.1 (Real.sqrt_pos.2 (hp p).2.2.2.1)).ne'

/-- The velocity of an oval does not vanish. -/
theorem deriv_linkedOval_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (t : ℝ) :
    deriv (linkedOval u i) t ≠ 0 := by
  obtain ⟨ha, he⟩ := direction_coeff_pos hu
  set a := 1 + u / 2
  set b := u * (√3 / 2)
  set e := 1 - u + u * √3
  set x : ℝ → ℝ := fun s => directionFst u (ovalParam u i s) with hxdef
  set y : ℝ → ℝ := fun s => directionSnd u (ovalParam u i s) with hydef
  set τ := ovalParam u i t with hτ
  have hparam : HasDerivAt (ovalParam u i) 1 t := (hasDerivAt_id t).sub_const _
  have hx : HasDerivAt x (a * -sin τ + b * cos τ) t := by
    refine ((((hparam.cos).const_mul a).add ((hparam.sin).const_mul b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => rfl)).congr_deriv ?_
    rw [← hτ]
    ring
  have hy : HasDerivAt y (e * cos τ) t := by
    refine (((hparam.sin).const_mul e).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => rfl)).congr_deriv ?_
    rw [← hτ]
    ring
  have hHc : ContDiff ℝ ∞ fun s => ovalScale u (x s) (y s) := by
    refine contDiff_ovalScale contDiff_const ?_ ?_ fun s => direction_ne_zero hu _
    · simp only [hxdef, directionFst, ovalParam]; fun_prop
    · simp only [hydef, directionSnd, ovalParam]; fun_prop
  have hH : HasDerivAt (fun s => ovalScale u (x s) (y s))
      (deriv (fun s => ovalScale u (x s) (y s)) t) t :=
    ((hHc.differentiable (by simp)) t).hasDerivAt
  set H' := deriv (fun s => ovalScale u (x s) (y s)) t
  have hp : HasDerivAt (ovalFst u i) (H' * x t + ovalScale u (x t) (y t) *
      (a * -sin τ + b * cos τ)) t := hH.mul hx
  have hq : HasDerivAt (ovalSnd u i) (H' * y t + ovalScale u (x t) (y t) * (e * cos τ)) t :=
    hH.mul hy
  intro h0
  have hcurve : DifferentiableAt ℝ (linkedOval u i) t := by
    rw [differentiableAt_euclidean]
    intro k
    simp only [linkedOval_apply]
    exact (((hp.mul_const _).add (hq.mul_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => diagonalCoord_planePoint u i _ _ k)).differentiableAt
  have hzero : planePoint i (H' * x t + ovalScale u (x t) (y t) * (a * -sin τ + b * cos τ))
      (H' * y t + ovalScale u (x t) (y t) * (e * cos τ)) = 0 := by
    refine eq_zero_of_diagonalCoord hu (funext fun k => ?_)
    have hk : HasDerivAt (fun s => linkedOval u i s k) ((deriv (linkedOval u i) t) k) t :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        hcurve.hasDerivAt
    rw [diagonalCoord_planePoint, Pi.zero_apply]
    refine HasDerivAt.unique ?_ (by simpa [h0] using hk)
    exact (((hp.mul_const _).add (hq.mul_const _))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s =>
        (linkedOval_apply u i s k).trans (diagonalCoord_planePoint u i _ _ k))
  have h00 : planePoint i 0 0 = 0 := by
    ext k; fin_cases i <;> fin_cases k <;> simp [planePoint]
  obtain ⟨e1, e2⟩ := planePoint_injective i (hzero.trans h00.symm)
  have hpos : 0 < ovalScale u (x t) (y t) := ovalScale_pos hu (direction_ne_zero hu _)
  have : ovalScale u (x t) (y t) * (a * e) = 0 := by
    have hxt : x t = a * cos τ + b * sin τ := rfl
    have hyt : y t = e * sin τ := rfl
    linear_combination x t * e2 - y t * e1 -
      ovalScale u (x t) (y t) * (a * e) * sin_sq_add_cos_sq τ -
      ovalScale u (x t) (y t) * (e * cos τ) * hxt +
      ovalScale u (x t) (y t) * (a * -sin τ + b * cos τ) * hyt
  exact (mul_pos hpos (mul_pos ha he)).ne' this

/-- The ovals of one time are simple and disjoint. -/
theorem linkedOval_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 3) (s t : ℝ)
    (h : linkedOval u i s = linkedOval u j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hpl : planePoint i (ovalFst u i s) (ovalSnd u i s) =
      planePoint j (ovalFst u j t) (ovalSnd u j t) :=
    diagonalCoord_injective hu (funext fun k => by
      rw [← linkedOval_apply, ← linkedOval_apply, h])
  have hH : ∀ i t, 0 < ovalScale u (directionFst u (ovalParam u i t))
      (directionSnd u (ovalParam u i t)) := fun i t => ovalScale_pos hu (direction_ne_zero hu _)
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨e1, e2⟩ := planePoint_injective i hpl
    obtain ⟨ha, he⟩ := direction_coeff_pos hu
    have hs0 := hH i s
    have ht0 := hH i t
    set H₁ := ovalScale u (directionFst u (ovalParam u i s)) (directionSnd u (ovalParam u i s))
    set H₂ := ovalScale u (directionFst u (ovalParam u i t)) (directionSnd u (ovalParam u i t))
    have es : H₁ * sin (ovalParam u i s) = H₂ * sin (ovalParam u i t) := by
      refine mul_left_cancel₀ he.ne' ?_
      change H₁ * ((1 - u + u * √3) * sin (ovalParam u i s)) =
        H₂ * ((1 - u + u * √3) * sin (ovalParam u i t)) at e2
      linear_combination e2
    have ec : H₁ * cos (ovalParam u i s) = H₂ * cos (ovalParam u i t) := by
      refine mul_left_cancel₀ ha.ne' ?_
      change H₁ * ((1 + u / 2) * cos (ovalParam u i s) + u * (√3 / 2) * sin (ovalParam u i s)) =
        H₂ * ((1 + u / 2) * cos (ovalParam u i t) + u * (√3 / 2) * sin (ovalParam u i t)) at e1
      linear_combination e1 - u * (√3 / 2) * es
    have hHH : H₁ = H₂ := by
      refine (pow_left_inj₀ hs0.le ht0.le two_ne_zero).1 ?_
      linear_combination (H₁ * sin (ovalParam u i s) + H₂ * sin (ovalParam u i t)) * es +
        (H₁ * cos (ovalParam u i s) + H₂ * cos (ovalParam u i t)) * ec -
        H₁ ^ 2 * sin_sq_add_cos_sq (ovalParam u i s) + H₂ ^ 2 * sin_sq_add_cos_sq (ovalParam u i t)
    rw [hHH] at es ec
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ ht0.ne' ec)
      (mul_left_cancel₀ ht0.ne' es)
    exact ⟨rfl, k, by rw [← hk, ovalParam, ovalParam]; ring⟩
  · exfalso
    have hsep : ∀ i j (s t : ℝ), ovalFst u i s = 0 → ovalSnd u j t = 0 →
        ovalSnd u i s = ovalFst u j t → False := by
      intro i j s t hp hq hr
      have hx : directionFst u (ovalParam u i s) = 0 :=
        (mul_eq_zero.1 hp).resolve_left (hH i s).ne'
      have hy : directionSnd u (ovalParam u j t) = 0 :=
        (mul_eq_zero.1 hq).resolve_left (hH j t).ne'
      have hlt := sq_ovalScale_axis_lt hu ((direction_ne_zero hu (ovalParam u j t)).resolve_right
        (not_not.2 hy)) ((direction_ne_zero hu (ovalParam u i s)).resolve_left (not_not.2 hx))
      simp only [ovalFst, ovalSnd, hx, hy] at hr
      rw [hr] at hlt
      exact lt_irrefl _ hlt
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hsep _ _ _ _ (congrFun hpl 1) (congrFun hpl 0).symm (congrFun hpl 2)
      | exact hsep _ _ _ _ (congrFun hpl 1).symm (congrFun hpl 0) (congrFun hpl 2).symm
      | exact hsep _ _ _ _ (congrFun hpl 2) (congrFun hpl 1).symm (congrFun hpl 0)
      | exact hsep _ _ _ _ (congrFun hpl 2).symm (congrFun hpl 1) (congrFun hpl 0).symm
      | exact hsep _ _ _ _ (congrFun hpl 0) (congrFun hpl 2).symm (congrFun hpl 1)
      | exact hsep _ _ _ _ (congrFun hpl 0).symm (congrFun hpl 2) (congrFun hpl 1).symm

theorem periodic_linkedOval (u : ℝ) (i : Fin 3) :
    Function.Periodic (linkedOval u i) (2 * π) := fun t => by
  have h : ovalParam u i (t + 2 * π) = ovalParam u i t + 2 * π := by
    simp only [ovalParam]; ring
  simp only [linkedOval, ovalFst, ovalSnd, directionFst, directionSnd, h, cos_add_two_pi,
    sin_add_two_pi]

/-- The ovals depend smoothly on the time, clipped to the unit interval, and the parameter. -/
theorem contDiff_linkedOval (i : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => linkedOval (smoothTransition p.1) i p.2 := by
  have hφ : ∀ p : ℝ × ℝ, smoothTransition p.1 ∈ Set.Icc (0 : ℝ) 1 := fun p =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      directionFst (smoothTransition p.1) (ovalParam (smoothTransition p.1) i p.2) := by
    simp only [directionFst, ovalParam]; fun_prop
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      directionSnd (smoothTransition p.1) (ovalParam (smoothTransition p.1) i p.2) := by
    simp only [directionSnd, ovalParam]; fun_prop
  have hH := contDiff_ovalScale hu hx hy fun p => direction_ne_zero (hφ p) _
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovalFst (smoothTransition p.1) i p.2 := hH.mul hx
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovalSnd (smoothTransition p.1) i p.2 := hH.mul hy
  rw [contDiff_euclidean]
  intro k
  simp only [linkedOval_apply]
  fin_cases i <;> fin_cases k <;> simp [diagonalCoord, planePoint] <;> fun_prop

/-- The ovals of one time as a link. -/
def ovalLink (u : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff (linkedOval (smoothTransition u))
    (fun i => (contDiff_linkedOval i).comp (contDiff_const.prodMk contDiff_id))
    (fun i => periodic_linkedOval _ i)
    (fun i t => deriv_linkedOval_ne_zero
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ i t)
    (linkedOval_injective ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)

/-- The three graphs over the angle about the vertical axis. -/
def borromeanGraph : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 := ovalLink 1

theorem isotopicB_ovalLink : (ovalLink 0).IsotopicB borromeanGraph :=
  ⟨ovalLink, fun i => Link.contMDiff_prod_iff_contDiff.2 (contDiff_linkedOval i), rfl, rfl⟩

/-- The ovals of the time `0` are the stereographic image of the Borromean rings. -/
theorem toSphere_ovalLink_zero : (ovalLink 0).toSphere = borromeanRings := by
  ext1 i t
  apply Subtype.ext
  rw [Link.coe_toSphere_apply]
  have hc : ovalLink 0 i t = linkedOval 0 i t := by simp [ovalLink]
  set c := cos t
  set s := sin t
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq t
  have h2c : cos (2 * t) = c ^ 2 - s ^ 2 := Real.cos_two_mul' t
  set R := √((c ^ 2 + 2 * s ^ 2) / ((2 * c ^ 2 + s ^ 2) * (c ^ 2 + s ^ 2))) with hR
  have hp : ovalFst 0 i t = R * c ∧ ovalSnd 0 i t = R * s := by
    simp [ovalFst, ovalSnd, ovalScale, directionFst, directionSnd, ovalParam, hR, c, s]
  have hd1 : 0 < 2 * c ^ 2 + s ^ 2 := by nlinarith
  have hR2 : R ^ 2 = (c ^ 2 + 2 * s ^ 2) / (2 * c ^ 2 + s ^ 2) := by
    rw [hR, Real.sq_sqrt (by positivity), show c ^ 2 + s ^ 2 = 1 by linarith, mul_one]
  have hn : ‖ovalLink 0 i t‖ ^ 2 = R ^ 2 := by
    rw [hc, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, linkedOval_apply, hp.1, hp.2]
    fin_cases i <;> simp [diagonalCoord, planePoint] <;> linear_combination R ^ 2 * hsc
  have hh : (R ^ 2 - 1) / (R ^ 2 + 1) = borromeanHeight t := by
    rw [hR2, borromeanHeight, h2c, div_sub_one hd1.ne', div_add_one hd1.ne',
      div_div_div_cancel_right₀ hd1.ne', show c ^ 2 + 2 * s ^ 2 + (2 * c ^ 2 + s ^ 2) = 3 by
        linear_combination 3 * hsc]
    ring
  have hr : 2 * R / (R ^ 2 + 1) = borromeanRadius t := by
    rw [borromeanRadius, ← hh]
    have hpos : 0 < R ^ 2 + 1 := by positivity
    rw [show 1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2 = (2 * R / (R ^ 2 + 1)) ^ 2 by field_simp; ring,
      Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hpos.le)]
  rw [hn, hc]
  simp only [linkedOval_apply, hp.1, hp.2]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [diagonalCoord, planePoint, borromeanRings, borromeanCurve, ← hr, ← hh] <;> ring

/-- The graphs form the Borromean rings. -/
theorem isBorromeanRings_borromeanGraph : borromeanGraph.toSphere.IsBorromeanRings := by
  have h := (isotopicB_ovalLink.toSphere).symm
  rw [toSphere_ovalLink_zero] at h
  exact h.equivalent.unorientedEquivalent

/-- The distance from the axis of the graph `i` at the angle `t`. -/
def graphRadius (i : Fin 3) (t : ℝ) : ℝ :=
  4 + 4 * √3 / 3 * sin (2 * (t - 2 * π * ((i : ℕ) : ℝ) / 3))

/-- The height of the graph `i` at the angle `t`. -/
def graphHeight (i : Fin 3) (t : ℝ) : ℝ :=
  -(graphRadius i t * cos (t - 2 * π * ((i : ℕ) : ℝ) / 3))

/-- The curves of the graphs in cylindrical coordinates. -/
theorem borromeanGraph_apply (i : Fin 3) (t : ℝ) (k : Fin 3) :
    borromeanGraph i t k =
      ![graphRadius i t * cos t, graphRadius i t * sin t, graphHeight i t] k := by
  set α := t - 2 * π * ((i : ℕ) : ℝ) / 3 with hα
  set c := cos α with hc
  set s := sin α with hs
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq α
  have hc2 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have hs2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have hc4 : cos (4 * π / 3) = -(1 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  have hs4 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  have hτ : ovalParam 1 i t = α - 2 * π / 3 := by rw [ovalParam, hα]; ring
  have hx : directionFst 1 (ovalParam 1 i t) = -(3 / 2) * c + √3 / 2 * s := by
    rw [directionFst, hτ, cos_sub α, sin_sub α, hc2, hs2, ← hc, ← hs]
    linear_combination (-(c / 4)) * h3
  have hy : directionSnd 1 (ovalParam 1 i t) = -(√3 / 2) * s - 3 / 2 * c := by
    rw [directionSnd, hτ, sin_sub α, hc2, hs2, ← hc, ← hs]
    linear_combination (-(c / 2)) * h3
  set x := -(3 / 2) * c + √3 / 2 * s with hxv
  set y := -(√3 / 2) * s - 3 / 2 * c with hyv
  have hQ : x ^ 2 - x * y + y ^ 2 = (3 / 2) ^ 2 := by
    rw [hxv, hyv]
    linear_combination (3 / 4 * s ^ 2) * h3 + 9 / 4 * hsc
  have hq : ovalScale 1 x y * 3 = graphRadius i t := by
    rw [ovalScale, hQ, Real.sqrt_sq (by norm_num), graphRadius, ← hα, sin_two_mul, ← hs, ← hc,
      hxv, hyv]
    linear_combination (4 / 3 * s ^ 2) * h3 + 4 * hsc
  have ht : t = α + 2 * π * ((i : ℕ) : ℝ) / 3 := by rw [hα]; ring
  have happ : borromeanGraph i t = linkedOval 1 i t := by simp [borromeanGraph, ovalLink]
  rw [happ, linkedOval_apply, graphHeight, ← hq, ← hα]
  simp only [ovalFst, ovalSnd, hx, hy]
  generalize ovalScale 1 x y = G
  rw [ht, cos_add, sin_add, ← hc, ← hs, hxv, hyv]
  fin_cases i <;> fin_cases k <;>
    simp [diagonalCoord, planePoint, hc2, hs2, show 2 * π * (2 : ℝ) / 3 = 4 * π / 3 by ring, hc4,
      hs4] <;> ring_nf <;> simp [h3] <;> ring

end Knot

end
