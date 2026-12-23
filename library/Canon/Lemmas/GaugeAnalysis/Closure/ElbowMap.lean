/-
Planar maps that round the corners of a product with an interval.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rounding the two corners of a band

Depth `x` and position `t` near an annulus are read in elliptic coordinates
`x = sinh r sin θ`, `t = cosh r cos θ`.  The segment `r = 0` is the annulus, the lines `θ = 0` and
`θ = π` are the two sides, and the map is a local diffeomorphism off the two corners.  The map
`elbow` agrees with it for `r ≤ 1 / 2` and is `(sin s, cosh r)` for `r ≥ 2 / 3`.

## Main definitions

* `GaugeAnalysis.Closure.elliptic`, `GaugeAnalysis.Closure.elbow`: the two maps.
* `GaugeAnalysis.Closure.ellipticInv`: the inverse of the first on the half plane.

## Main results

* `GaugeAnalysis.Closure.injOn_elliptic`, `GaugeAnalysis.Closure.injOn_elbow`: injectivity.
* `GaugeAnalysis.Closure.injective_fderiv_elliptic`, `GaugeAnalysis.Closure.injective_fderiv_elbow`: the
  differentials are injective.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.Closure

/-- The weight of the elliptic coordinates in `elbow`: one for `r ≤ 1 / 2`, zero for
`r ≥ 2 / 3`. -/
def switch (r : ℝ) : ℝ := 1 - smoothTransition (6 * r - 3)

/-- The depth of the elbow per unit of `sin s`. -/
def width (r : ℝ) : ℝ := switch r * sinh r + (1 - switch r)

/-- The elliptic coordinates. -/
def elliptic (p : ℝ × ℝ) : ℝ × ℝ := (sinh p.1 * sin p.2, cosh p.1 * cos p.2)

/-- The elliptic coordinates switched off for large `r`. -/
def elbow (p : ℝ × ℝ) : ℝ × ℝ :=
  (width p.1 * sin p.2, cosh p.1 * (switch p.1 * cos p.2 + (1 - switch p.1)))

/-- The switch is on up to `1 / 2`. -/
theorem switch_of_le {r : ℝ} (h : r ≤ 1 / 2) : switch r = 1 := by
  rw [switch, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The switch is off from `2 / 3` on. -/
theorem switch_of_ge {r : ℝ} (h : 2 / 3 ≤ r) : switch r = 0 := by
  rw [switch, smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The switch is nonnegative. -/
theorem switch_nonneg (r : ℝ) : 0 ≤ switch r := sub_nonneg.2 (smoothTransition.le_one _)

/-- The switch is at most one. -/
theorem switch_le_one (r : ℝ) : switch r ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)

/-- The switch only turns off. -/
theorem antitone_switch : Antitone switch := fun a b h => by
  have := smoothTransition.monotone (show 6 * a - 3 ≤ 6 * b - 3 by linarith)
  simp only [switch]
  linarith

/-- The switch is smooth. -/
theorem contDiff_switch : ContDiff ℝ ∞ switch :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The width is smooth. -/
theorem contDiff_width : ContDiff ℝ ∞ width :=
  (contDiff_switch.mul contDiff_sinh).add (contDiff_const.sub contDiff_switch)

/-- Elliptic coordinates are smooth. -/
theorem contDiff_elliptic : ContDiff ℝ ∞ elliptic :=
  ((contDiff_sinh.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd)).prodMk
    ((contDiff_cosh.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd))

/-- The elbow is smooth. -/
theorem contDiff_elbow : ContDiff ℝ ∞ elbow :=
  ((contDiff_width.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd)).prodMk
    ((contDiff_cosh.comp contDiff_fst).mul
      (((contDiff_switch.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)).add
        (contDiff_const.sub (contDiff_switch.comp contDiff_fst))))

/-- The elbow is elliptic near the corner. -/
theorem elbow_of_le {r : ℝ} (h : r ≤ 1 / 2) (s : ℝ) : elbow (r, s) = elliptic (r, s) := by
  simp [elbow, elliptic, width, switch_of_le h]

/-- Away from the corner the elbow is a product. -/
theorem elbow_of_ge {r : ℝ} (h : 2 / 3 ≤ r) (s : ℝ) : elbow (r, s) = (sin s, cosh r) := by
  simp [elbow, width, switch_of_ge h]

/-- The bound that makes the width monotone. -/
theorem sinh_two_thirds_le_one : sinh (2 / 3 : ℝ) ≤ 1 := by
  have h : exp (2 / 3 : ℝ) = exp (1 / 3) * exp (1 / 3) := by
    rw [← exp_add]
    norm_num
  have h1 : exp (1 / 3 : ℝ) ≤ 3 / 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h2 := add_one_le_exp (-(2 / 3) : ℝ)
  rw [sinh_eq, h]
  nlinarith [exp_pos (1 / 3 : ℝ)]

/-- Where the switch is on, `sinh` is at most one. -/
theorem switch_mul_sinh_le (r : ℝ) : switch r * sinh r ≤ switch r := by
  rcases le_or_gt (2 / 3) r with h | h
  · simp [switch_of_ge h]
  · exact mul_le_of_le_one_right (switch_nonneg r)
      ((sinh_le_sinh.2 h.le).trans sinh_two_thirds_le_one)

/-- The width is at most one. -/
theorem width_le_one (r : ℝ) : width r ≤ 1 := by
  have := switch_mul_sinh_le r
  simp only [width]
  linarith

/-- The width does not decrease. -/
theorem monotone_width : Monotone width := fun a b h => by
  have h1 : 0 ≤ switch b * (sinh b - sinh a) :=
    mul_nonneg (switch_nonneg b) (sub_nonneg.2 (sinh_le_sinh.2 h))
  have h2 : 0 ≤ (switch a - switch b) * (1 - sinh a) := by
    rcases le_or_gt (2 / 3) a with ha | ha
    · simp [switch_of_ge ha, switch_of_ge (ha.trans h)]
    · exact mul_nonneg (sub_nonneg.2 (antitone_switch h))
        (sub_nonneg.2 ((sinh_le_sinh.2 ha.le).trans sinh_two_thirds_le_one))
  simp only [width]
  nlinarith

/-- The width is positive for positive radius. -/
theorem width_pos {r : ℝ} (hr : 0 < r) : 0 < width r := by
  rcases le_or_gt r (1 / 2) with h | h
  · simp [width, switch_of_le h, sinh_pos_iff.2 hr]
  · refine lt_of_lt_of_le ?_ (monotone_width h.le)
    rw [width, switch_of_le le_rfl]
    simp

/-- The height factor of the elbow is positive. -/
theorem bracket_pos {r s : ℝ} (hs : s ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < switch r * cos s + (1 - switch r) := by
  have hc := cos_pos_of_mem_Ioo hs
  rcases (switch_nonneg r).eq_or_lt with h | h
  · simp [← h]
  · have := switch_le_one r
    have := mul_pos h hc
    linarith

/-- The second coordinate of the elbow is positive. -/
theorem elbow_snd_pos {r s : ℝ} (hs : s ∈ Ioo (-(π / 2)) (π / 2)) : 0 < (elbow (r, s)).2 :=
  mul_pos (cosh_pos r) (bracket_pos hs)

/-- The depth of the elbow is at most `|s|`. -/
theorem abs_elbow_fst_le {r : ℝ} (hr : 0 < r) (s : ℝ) : |(elbow (r, s)).1| ≤ |s| := by
  simp only [elbow, abs_mul, abs_of_pos (width_pos hr)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (width_le_one r)).trans abs_sin_le_abs

/-- The depth of the elbow has the sign of `s`. -/
theorem elbow_fst_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs' : s < π / 2) :
    0 < (elbow (r, s)).1 :=
  mul_pos (width_pos hr) (sin_pos_of_pos_of_lt_pi hs (by linarith))

/-- **The elbow is injective.** -/
theorem injOn_elbow : InjOn elbow (Ioi 0 ×ˢ Ioo (-(π / 2)) (π / 2)) := by
  have key : ∀ r r' s s' : ℝ, 0 < r → r < r' → s ∈ Ioo (-(π / 2)) (π / 2) →
      s' ∈ Ioo (-(π / 2)) (π / 2) → elbow (r, s) ≠ elbow (r', s') := by
    intro r r' s s' hr h hs hs' e
    have e1 : width r * sin s = width r' * sin s' := congrArg Prod.fst e
    have e2 : cosh r * (switch r * cos s + (1 - switch r)) =
        cosh r' * (switch r' * cos s' + (1 - switch r')) := congrArg Prod.snd e
    have hw : width r ≤ width r' := monotone_width h.le
    have hw0 : 0 < width r := width_pos hr
    have hsin : sin s' ^ 2 ≤ sin s ^ 2 := by
      have e3 : width r ^ 2 * sin s ^ 2 = width r' ^ 2 * sin s' ^ 2 := by
        rw [← mul_pow, e1, mul_pow]
      have h4 : width r ^ 2 * sin s' ^ 2 ≤ width r' ^ 2 * sin s' ^ 2 := by gcongr
      nlinarith [pow_pos hw0 2]
    have hc : cos s ≤ cos s' := by
      have h1 := sin_sq_add_cos_sq s
      have h2 := sin_sq_add_cos_sq s'
      nlinarith [cos_pos_of_mem_Ioo hs, cos_pos_of_mem_Ioo hs']
    have hb : switch r * cos s + (1 - switch r) ≤ switch r' * cos s' + (1 - switch r') := by
      have := antitone_switch h.le
      nlinarith [cos_le_one s, switch_nonneg r']
    have hlt : cosh r < cosh r' := by
      rw [cosh_lt_cosh, abs_of_pos hr, abs_of_pos (hr.trans h)]
      exact h
    have := bracket_pos (r := r) hs
    nlinarith [cosh_pos r']
  rintro ⟨r, s⟩ ⟨hr, hs⟩ ⟨r', s'⟩ ⟨hr', hs'⟩ e
  rcases lt_trichotomy r r' with h | rfl | h
  · exact absurd e (key r r' s s' hr h hs hs')
  · have e1 : width r * sin s = width r * sin s' := congrArg Prod.fst e
    exact Prod.ext rfl (injOn_sin ⟨hs.1.le, hs.2.le⟩ ⟨hs'.1.le, hs'.2.le⟩
      (mul_left_cancel₀ (width_pos hr).ne' e1))
  · exact absurd e.symm (key r' r s' s hr' h hs' hs)

/-- A map of the plane with partial derivatives of non-zero determinant has injective
differential. -/
theorem injective_fderiv_of_partials {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) {a b : ℝ × ℝ} (ha : HasDerivAt (fun u => F (u, p.2)) a p.1)
    (hb : HasDerivAt (fun u => F (p.1, u)) b p.2) (hd : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    Function.Injective (fderiv ℝ F p) := by
  have hA : fderiv ℝ F p (1, 0) = a := (hF.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))).unique ha
  have hB : fderiv ℝ F p (0, 1) = b := (hF.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).unique hb
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, hA, hB] at hv
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have e1 : v.1 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination b.2 * h1 - b.1 * h2
  have e2 : v.2 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination a.1 * h2 - a.2 * h1
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hd) ((mul_eq_zero.1 e2).resolve_right hd)

/-- The elliptic coordinates are a local diffeomorphism off the two corners. -/
theorem injective_fderiv_elliptic {p : ℝ × ℝ} (h : p.1 ≠ 0 ∨ sin p.2 ≠ 0) :
    Function.Injective (fderiv ℝ elliptic p) := by
  refine injective_fderiv_of_partials (contDiff_elliptic.differentiable (by simp) p)
    (a := (cosh p.1 * sin p.2, sinh p.1 * cos p.2))
    (b := (sinh p.1 * cos p.2, cosh p.1 * -sin p.2))
    (show HasDerivAt (fun u => (sinh u * sin p.2, cosh u * cos p.2)) _ p.1 from
      ((hasDerivAt_sinh p.1).mul_const _).prodMk ((hasDerivAt_cosh p.1).mul_const _))
    (show HasDerivAt (fun u => (sinh p.1 * sin u, cosh p.1 * cos u)) _ p.2 from
      ((hasDerivAt_sin p.2).const_mul _).prodMk ((hasDerivAt_cos p.2).const_mul _))
    (ne_of_lt ?_)
  have h1 := sin_sq_add_cos_sq p.2
  have h2 := cosh_sq p.1
  have h3 : 0 < sinh p.1 ^ 2 + sin p.2 ^ 2 := by
    rcases h with h | h
    · have : sinh p.1 ≠ 0 := sinh_ne_zero.2 h
      positivity
    · positivity
  nlinarith

/-- **The elbow is a local diffeomorphism.** -/
theorem injective_fderiv_elbow {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (-(π / 2)) (π / 2)) :
    Function.Injective (fderiv ℝ elbow (r, s)) := by
  obtain ⟨dw, hdw, hw⟩ : ∃ d, 0 ≤ d ∧ HasDerivAt width d r :=
    ⟨_, monotone_width.deriv_nonneg, (contDiff_width.differentiable (by simp) r).hasDerivAt⟩
  obtain ⟨dc, hdc, hc⟩ : ∃ d, d ≤ 0 ∧ HasDerivAt switch d r :=
    ⟨_, antitone_switch.deriv_nonpos, (contDiff_switch.differentiable (by simp) r).hasDerivAt⟩
  refine injective_fderiv_of_partials (p := (r, s)) (contDiff_elbow.differentiable (by simp) _)
    (a := (dw * sin s, sinh r * (switch r * cos s + (1 - switch r)) +
      cosh r * (dc * cos s + -dc)))
    (b := (width r * cos s, cosh r * (switch r * -sin s)))
    (show HasDerivAt
        (fun u => (width u * sin s, cosh u * (switch u * cos s + (1 - switch u)))) _ r from
      (hw.mul_const _).prodMk
        ((hasDerivAt_cosh r).fun_mul ((hc.mul_const _).fun_add (hc.const_sub 1))))
    (show HasDerivAt
        (fun u => (width r * sin u, cosh r * (switch r * cos u + (1 - switch r)))) _ s from
      ((hasDerivAt_sin s).const_mul _).prodMk
        ((((hasDerivAt_cos s).const_mul _).add_const _).const_mul _)) (ne_of_lt ?_)
  have hcs := cos_pos_of_mem_Ioo hs
  have h1 : 0 ≤ cosh r * (dc * cos s + -dc) :=
    mul_nonneg (cosh_pos r).le (by nlinarith [cos_le_one s])
  have h2 : 0 < sinh r * (switch r * cos s + (1 - switch r)) + cosh r * (dc * cos s + -dc) :=
    add_pos_of_pos_of_nonneg (mul_pos (sinh_pos_iff.2 hr) (bracket_pos hs)) h1
  have h3 : 0 < width r * cos s * (sinh r * (switch r * cos s + (1 - switch r)) +
      cosh r * (dc * cos s + -dc)) := mul_pos (mul_pos (width_pos hr) hcs) h2
  have h4 : 0 ≤ dw * (cosh r * switch r) * sin s ^ 2 :=
    mul_nonneg (mul_nonneg hdw (mul_nonneg (cosh_pos r).le (switch_nonneg r))) (sq_nonneg _)
  simp only
  nlinarith

/-! ### The inverse of the elliptic coordinates -/

/-- The inverse of the elliptic coordinates on the closed half plane: half the sum and half the
difference of the distances to the two corners give `cosh r` and `cos θ`. -/
def ellipticInv (q : ℝ × ℝ) : ℝ × ℝ :=
  (arcosh ((√(q.1 ^ 2 + (q.2 + 1) ^ 2) + √(q.1 ^ 2 + (q.2 - 1) ^ 2)) / 2),
    arccos ((√(q.1 ^ 2 + (q.2 + 1) ^ 2) - √(q.1 ^ 2 + (q.2 - 1) ^ 2)) / 2))

/-- The distances of an elliptic point from the two foci. -/
theorem sqrt_dist_elliptic (r θ : ℝ) :
    √((elliptic (r, θ)).1 ^ 2 + ((elliptic (r, θ)).2 + 1) ^ 2) = cosh r + cos θ ∧
    √((elliptic (r, θ)).1 ^ 2 + ((elliptic (r, θ)).2 - 1) ^ 2) = cosh r - cos θ := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := cosh_sq r
  have h3 := one_le_cosh r
  constructor <;> rw [sqrt_eq_iff_mul_self_eq (by positivity)
    (by linarith [neg_one_le_cos θ, cos_le_one θ])] <;> simp only [elliptic] <;> nlinarith

/-- The half sum and half difference of the distances to the corners are in range. -/
theorem half_sum_dist_bounds (x t : ℝ) :
    1 ≤ (√(x ^ 2 + (t + 1) ^ 2) + √(x ^ 2 + (t - 1) ^ 2)) / 2 ∧
    (√(x ^ 2 + (t + 1) ^ 2) - √(x ^ 2 + (t - 1) ^ 2)) / 2 ∈ Icc (-1 : ℝ) 1 := by
  set A := √(x ^ 2 + (t + 1) ^ 2)
  set B := √(x ^ 2 + (t - 1) ^ 2)
  have hA : A ^ 2 = x ^ 2 + (t + 1) ^ 2 := sq_sqrt (by positivity)
  have hB : B ^ 2 = x ^ 2 + (t - 1) ^ 2 := sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := sqrt_nonneg _
  have hB0 : 0 ≤ B := sqrt_nonneg _
  have a1 : t + 1 ≤ A := le_sqrt_of_sq_le (by nlinarith)
  have b1 : -(t - 1) ≤ B := le_sqrt_of_sq_le (by nlinarith)
  have hAB : |(A * A) - (B * B)| = 4 * |t| := by
    rw [show A * A - B * B = 4 * t by nlinarith, abs_mul]
    norm_num
  refine ⟨by linarith, abs_le.1 ?_⟩
  rw [abs_div, abs_two, div_le_one two_pos]
  by_contra! h
  have : 0 < |A - B| := two_pos.trans h
  have h4 : |A - B| * (A + B) = 4 * |t| := by
    rw [← hAB, show A * A - B * B = (A - B) * (A + B) by ring, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ A + B by linarith)]
  have h5 : 2 * |t| ≤ A + B := by
    rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith [show t - 1 ≤ B from le_sqrt_of_sq_le (by nlinarith)]
    · linarith [show -(t + 1) ≤ A from le_sqrt_of_sq_le (by nlinarith)]
  nlinarith

/-- The inverse is continuous. -/
theorem continuous_ellipticInv : Continuous ellipticInv := by
  refine Continuous.prodMk ?_ (continuous_arccos.comp (by fun_prop))
  exact continuousOn_arcosh.comp_continuous (by fun_prop) fun q => (half_sum_dist_bounds _ _).1

/-- The inverse undoes the elliptic coordinates for `r ≥ 0` and `0 ≤ θ ≤ π`. -/
theorem ellipticInv_elliptic {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    ellipticInv (elliptic (r, θ)) = (r, θ) := by
  rw [ellipticInv, (sqrt_dist_elliptic r θ).1, (sqrt_dist_elliptic r θ).2]
  rw [show (cosh r + cos θ + (cosh r - cos θ)) / 2 = cosh r by ring,
    show (cosh r + cos θ - (cosh r - cos θ)) / 2 = cos θ by ring, arcosh_cosh hr,
    arccos_cos hθ.1 hθ.2]

/-- The elliptic coordinates undo the inverse on the closed half plane. -/
theorem elliptic_ellipticInv {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    elliptic (ellipticInv (x, t)) = (x, t) := by
  obtain ⟨h1, h2⟩ := half_sum_dist_bounds x t
  have hA : √(x ^ 2 + (t + 1) ^ 2) ^ 2 = x ^ 2 + (t + 1) ^ 2 := sq_sqrt (by positivity)
  have hB : √(x ^ 2 + (t - 1) ^ 2) ^ 2 = x ^ 2 + (t - 1) ^ 2 := sq_sqrt (by positivity)
  simp only [elliptic, ellipticInv, sinh_arcosh h1, cosh_arcosh h1, sin_arccos,
    cos_arccos h2.1 h2.2, Prod.ext_iff]
  constructor
  · rw [← sqrt_mul (by nlinarith), sqrt_eq_iff_mul_self_eq (by nlinarith [h2.1, h2.2]) hx]
    nlinarith
  · nlinarith

/-- The inverse lies in the closed half strip. -/
theorem ellipticInv_mem (q : ℝ × ℝ) : ellipticInv q ∈ Ici 0 ×ˢ Icc 0 π :=
  ⟨arcosh_nonneg (half_sum_dist_bounds _ _).1, arccos_nonneg _, arccos_le_pi _⟩

/-- **The elliptic coordinates are injective** for `0 < θ < π`. -/
theorem injOn_elliptic : InjOn elliptic (univ ×ˢ Ioo 0 π) := by
  rintro ⟨r, θ⟩ ⟨-, hθ⟩ ⟨r', θ'⟩ ⟨-, hθ'⟩ e
  obtain ⟨a1, a2⟩ := sqrt_dist_elliptic r θ
  obtain ⟨b1, b2⟩ := sqrt_dist_elliptic r' θ'
  rw [e] at a1 a2
  have hc : cos θ = cos θ' := by linarith
  obtain rfl : θ = θ' := injOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ'.1.le, hθ'.2.le⟩ hc
  exact Prod.ext (sinh_injective (mul_right_cancel₀ (sin_pos_of_mem_Ioo hθ).ne'
    (congrArg Prod.fst e))) rfl

end GaugeAnalysis.Closure
