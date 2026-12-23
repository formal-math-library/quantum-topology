/-
The functions of the band model of Seifert's algorithm.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The functions of the band model

The half-twisted band at a crossing is parametrised by the rectangle `[-3/4, 3/4] × [-1, 1]`:
with the bump `g u = f (1/4 - u²) / 4`, the profile `ρ u = √(u² + g u)` and the mean height
`Z u = f (9/16 - u²) / 2`, where `f` is `expNegInvGlue`, the point `(u, t)` goes to
`(u ρ(t u) / ρ u, t u, Z u + t g u)`.  The sides `t = 1` and `t = -1` go to the over strand, at
the height `Z + g`, and to the under strand, at the height `Z - g`.  This file contains these
functions, their elementary properties and the injectivity of the parametrisation.  It contains
auxiliary definitions and lemmas only.

## Main statements

* `Knot.SeifertAlgorithm.injOn_bandMap`: the parametrisation is injective on the rectangle.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

/-- The bump `g u = f (1/4 - u²) / 4` of the band model, where `f` is `expNegInvGlue`: it is
positive for `|u| < 1/2` and zero from there on. -/
def bandBump (u : ℝ) : ℝ := expNegInvGlue (1 / 4 - u ^ 2) / 4

/-- The profile `ρ u = √(u² + g u)` of the two arcs of the smoothing in the band model. -/
def bandRho (u : ℝ) : ℝ := √(u ^ 2 + bandBump u)

/-- The mean height `Z u = f (9/16 - u²) / 2` of the two strands in the band model, where `f` is
`expNegInvGlue`. -/
def bandHeight (u : ℝ) : ℝ := expNegInvGlue (9 / 16 - u ^ 2) / 2

/-- The parametrisation `(u, t) ↦ (u ρ(t u) / ρ u, t u, Z u + t g u)` of the band model. -/
def bandMap (w : ℝ × ℝ) : E3 :=
  !₂[w.1 * bandRho (w.2 * w.1) / bandRho w.1, w.2 * w.1, bandHeight w.1 + w.2 * bandBump w.1]

/-- The rectangle `[-3/4, 3/4] × [-1, 1]` of parameters of the band model. -/
def bandRect : Set (ℝ × ℝ) := Icc (-(3 / 4)) (3 / 4) ×ˢ Icc (-1) 1

/-- The height `Z + g` of the over strand of the band model. -/
def bandOver (y : ℝ) : ℝ := bandHeight y + bandBump y

/-- The height `Z - g` of the under strand of the band model. -/
def bandUnder (y : ℝ) : ℝ := bandHeight y - bandBump y

/-- The band of the model: the image of the rectangle of parameters. -/
def band : Set E3 := bandMap '' bandRect

/-- The height below which the band of the model consists of vertical walls. -/
def bandLow : ℝ := bandHeight (5 / 8) / 2

/-- The two long sides `t = 1` and `t = -1` of the rectangle of parameters. -/
def bandSides : Set (ℝ × ℝ) := {w | w ∈ bandRect ∧ (w.2 = 1 ∨ w.2 = -1)}

/-- The function `expNegInvGlue` is at most `1`. -/
theorem expNegInvGlue_le_one' (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact zero_le_one
  · have h1 : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
    rw [h1, Real.exp_le_one_iff]
    simpa using (inv_pos.2 hx).le

/-- The bump of the band model is smooth. -/
theorem contDiff_bandBump : ContDiff ℝ ∞ bandBump := by
  unfold bandBump
  exact (expNegInvGlue.contDiff.comp (by fun_prop)).div_const _

/-- The bump of the band model is even. -/
theorem bandBump_neg (u : ℝ) : bandBump (-u) = bandBump u := by simp [bandBump]

/-- The bump of the band model is nonnegative. -/
theorem bandBump_nonneg (u : ℝ) : 0 ≤ bandBump u :=
  div_nonneg (expNegInvGlue.nonneg _) (by norm_num)

/-- The bump of the band model is at most `1/4`. -/
theorem bandBump_le (u : ℝ) : bandBump u ≤ 1 / 4 := by
  unfold bandBump
  have := expNegInvGlue_le_one' (1 / 4 - u ^ 2)
  linarith

/-- The bump of the band model vanishes for `1/2 ≤ |u|`. -/
theorem bandBump_eq_zero {u : ℝ} (hu : 1 / 2 ≤ |u|) : bandBump u = 0 := by
  have h : 1 / 4 - u ^ 2 ≤ 0 := by
    have := abs_nonneg u
    nlinarith [sq_abs u]
  rw [bandBump, expNegInvGlue.zero_of_nonpos h, zero_div]

/-- The bump of the band model is positive for `|u| < 1/2`. -/
theorem bandBump_pos {u : ℝ} (hu : |u| < 1 / 2) : 0 < bandBump u := by
  have h : 0 < 1 / 4 - u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u]
  exact div_pos (expNegInvGlue.pos_of_pos h) (by norm_num)

/-- The bump of the band model decreases with `|u|`. -/
theorem bandBump_anti {u v : ℝ} (h : |u| ≤ |v|) : bandBump v ≤ bandBump u := by
  unfold bandBump
  have h2 : v ^ 2 ≥ u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u, sq_abs v]
  have := expNegInvGlue.monotone (show 1 / 4 - v ^ 2 ≤ 1 / 4 - u ^ 2 by linarith)
  linarith

/-- The mean height of the band model is smooth. -/
theorem contDiff_bandHeight : ContDiff ℝ ∞ bandHeight := by
  unfold bandHeight
  exact (expNegInvGlue.contDiff.comp (by fun_prop)).div_const _

/-- The mean height of the band model is even. -/
theorem bandHeight_neg (u : ℝ) : bandHeight (-u) = bandHeight u := by simp [bandHeight]

/-- The mean height of the band model is nonnegative. -/
theorem bandHeight_nonneg (u : ℝ) : 0 ≤ bandHeight u :=
  div_nonneg (expNegInvGlue.nonneg _) (by norm_num)

/-- The mean height of the band model is at most `1/2`. -/
theorem bandHeight_le (u : ℝ) : bandHeight u ≤ 1 / 2 := by
  unfold bandHeight
  have := expNegInvGlue_le_one' (9 / 16 - u ^ 2)
  linarith

/-- The mean height of the band model vanishes for `3/4 ≤ |u|`. -/
theorem bandHeight_eq_zero {u : ℝ} (hu : 3 / 4 ≤ |u|) : bandHeight u = 0 := by
  have h : 9 / 16 - u ^ 2 ≤ 0 := by
    have := abs_nonneg u
    nlinarith [sq_abs u]
  rw [bandHeight, expNegInvGlue.zero_of_nonpos h, zero_div]

/-- The mean height of the band model is positive for `|u| < 3/4`. -/
theorem bandHeight_pos {u : ℝ} (hu : |u| < 3 / 4) : 0 < bandHeight u := by
  have h : 0 < 9 / 16 - u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u]
  exact div_pos (expNegInvGlue.pos_of_pos h) (by norm_num)

/-- The mean height of the band model decreases with `|u|`. -/
theorem bandHeight_anti {u v : ℝ} (h : |u| ≤ |v|) : bandHeight v ≤ bandHeight u := by
  unfold bandHeight
  have h2 : v ^ 2 ≥ u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u, sq_abs v]
  have := expNegInvGlue.monotone (show 9 / 16 - v ^ 2 ≤ 9 / 16 - u ^ 2 by linarith)
  linarith

/-- The mean height of the band model decreases strictly with `|u|` up to `3/4`. -/
theorem bandHeight_lt {u v : ℝ} (h : |u| < |v|) (hv : |v| ≤ 3 / 4) :
    bandHeight v < bandHeight u := by
  unfold bandHeight
  have h2 : v ^ 2 > u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u, sq_abs v]
  have h3 : 0 ≤ 9 / 16 - v ^ 2 := by
    have := abs_nonneg v
    nlinarith [sq_abs v]
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4, expNegInvGlue.zero]
    have := expNegInvGlue.pos_of_pos (show 0 < 9 / 16 - u ^ 2 by linarith)
    linarith
  · have := expNegInvGlue_lt_of_pos_of_lt h4 (show 9 / 16 - v ^ 2 < 9 / 16 - u ^ 2 by linarith)
    linarith

/-- Two points of `[-3/4, 3/4]` with the same mean height have the same absolute value. -/
theorem abs_eq_of_bandHeight_eq {u v : ℝ} (hu : |u| ≤ 3 / 4) (hv : |v| ≤ 3 / 4)
    (h : bandHeight u = bandHeight v) : |u| = |v| := by
  rcases lt_trichotomy |u| |v| with h1 | h1 | h1
  · exact absurd h (bandHeight_lt h1 hv).ne'
  · exact h1
  · exact absurd h (bandHeight_lt h1 hu).ne

/-- The bump of the band model is at most half of the mean height. -/
theorem bandBump_le_bandHeight (u : ℝ) : bandBump u ≤ bandHeight u / 2 := by
  unfold bandBump bandHeight
  have := expNegInvGlue.monotone (show 1 / 4 - u ^ 2 ≤ 9 / 16 - u ^ 2 by linarith)
  linarith

/-- The square of the profile of the band model. -/
theorem bandRho_sq (u : ℝ) : bandRho u ^ 2 = u ^ 2 + bandBump u :=
  Real.sq_sqrt (add_nonneg (sq_nonneg u) (bandBump_nonneg u))

/-- The profile of the band model is positive. -/
theorem bandRho_pos (u : ℝ) : 0 < bandRho u := by
  refine Real.sqrt_pos.2 ?_
  rcases lt_or_ge |u| (1 / 2) with h | h
  · have := bandBump_pos h
    positivity
  · have h1 : 0 < |u| := by linarith
    have h2 := abs_pos.1 h1
    have := bandBump_nonneg u
    positivity

/-- The profile of the band model is smooth. -/
theorem contDiff_bandRho : ContDiff ℝ ∞ bandRho := by
  unfold bandRho
  refine ContDiff.sqrt (by have := contDiff_bandBump; fun_prop) fun u => ?_
  have := bandRho_pos u
  rw [bandRho, Real.sqrt_pos] at this
  exact this.ne'

/-- The profile of the band model is even. -/
theorem bandRho_neg (u : ℝ) : bandRho (-u) = bandRho u := by simp [bandRho, bandBump_neg]

/-- The profile of the band model is at least `|u|`. -/
theorem abs_le_bandRho (u : ℝ) : |u| ≤ bandRho u := by
  rw [bandRho, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by have := bandBump_nonneg u; linarith)

/-- The profile of the band model is `|u|` for `1/2 ≤ |u|`. -/
theorem bandRho_eq {u : ℝ} (hu : 1 / 2 ≤ |u|) : bandRho u = |u| := by
  rw [bandRho, bandBump_eq_zero hu, add_zero, Real.sqrt_sq_eq_abs]

/-- The profile of the band model is at most `3/4` on `[-3/4, 3/4]`. -/
theorem bandRho_le {u : ℝ} (hu : |u| ≤ 3 / 4) : bandRho u ≤ 3 / 4 := by
  rw [bandRho, show (3 / 4 : ℝ) = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  rcases lt_or_ge |u| (1 / 2) with h | h
  · have := bandBump_le u
    have := abs_nonneg u
    nlinarith [sq_abs u]
  · rw [bandBump_eq_zero h]
    have := abs_nonneg u
    nlinarith [sq_abs u]

/-- If `u / ρ u = v / ρ v`, then `u = v`, or both points lie outside the middle part
`|u| < 1/2`, on the same side of it. -/
theorem eq_or_of_mul_bandRho_eq {u v : ℝ} (h : u * bandRho v = v * bandRho u) :
    u = v ∨ (1 / 2 ≤ |u| ∧ 1 / 2 ≤ |v| ∧ 0 < u * v) := by
  have hsq : u ^ 2 * bandBump v = v ^ 2 * bandBump u := by
    have h1 : (u * bandRho v) ^ 2 = (v * bandRho u) ^ 2 := by rw [h]
    rw [mul_pow, mul_pow, bandRho_sq, bandRho_sq] at h1
    linarith
  have hu := bandRho_pos u
  have hv := bandRho_pos v
  have key : ∀ {a b : ℝ}, |a| < |b| → a ^ 2 * bandBump b = b ^ 2 * bandBump a → 1 / 2 ≤ |a| := by
    intro a b hab h1
    by_contra hc
    have h2 := bandBump_pos (not_le.1 hc)
    have h3 := bandBump_anti hab.le
    have h4 : a ^ 2 < b ^ 2 := by
      have := abs_nonneg a
      nlinarith [sq_abs a, sq_abs b]
    nlinarith [sq_nonneg a]
  have hpos : u ≠ 0 → 0 < u * v := by
    intro hu0
    have h1 : u * v * bandRho u = u ^ 2 * bandRho v := by linear_combination (-u) * h
    have h2 : 0 < u * v * bandRho u := by
      rw [h1]
      positivity
    exact (mul_pos_iff_of_pos_right hu).1 h2
  rcases lt_trichotomy |u| |v| with h1 | h1 | h1
  · have h2 := key h1 hsq
    exact Or.inr ⟨h2, by linarith, hpos (abs_pos.1 (by linarith))⟩
  · rcases abs_eq_abs.1 h1 with h2 | h2
    · exact Or.inl h2
    · rw [h2, bandRho_neg] at h
      have h3 : v = 0 := by
        have : v * bandRho v = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hv.ne'
      rw [h2, h3]
      simp
  · have h2 := key h1 hsq.symm
    exact Or.inr ⟨by linarith, h2, hpos (abs_pos.1 (by linarith [abs_nonneg v]))⟩

/-- The first coordinate of the parametrisation of the band model. -/
@[simp]
theorem bandMap_apply_zero (w : ℝ × ℝ) :
    bandMap w 0 = w.1 * bandRho (w.2 * w.1) / bandRho w.1 := rfl

/-- The second coordinate of the parametrisation of the band model. -/
@[simp]
theorem bandMap_apply_one (w : ℝ × ℝ) : bandMap w 1 = w.2 * w.1 := rfl

/-- The height of the parametrisation of the band model. -/
@[simp]
theorem bandMap_apply_two (w : ℝ × ℝ) : bandMap w 2 = bandHeight w.1 + w.2 * bandBump w.1 := rfl

/-- Two points of `ℝ³` with the same three coordinates are equal. -/
theorem eq_of_apply {q q' : E3} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) (h2 : q 2 = q' 2) :
    q = q' := by
  ext i
  fin_cases i <;> assumption

/-- The parametrisation of the band model is smooth. -/
theorem contDiff_bandMap : ContDiff ℝ ∞ bandMap := by
  have h1 := contDiff_bandRho
  have h2 := contDiff_bandHeight
  have h3 := contDiff_bandBump
  refine (contDiff_piLp (p := 2)).2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun w : ℝ × ℝ => w.1 * bandRho (w.2 * w.1) / bandRho w.1
    refine ContDiff.div ?_ (h1.comp contDiff_fst) fun w => (bandRho_pos w.1).ne'
    exact contDiff_fst.mul (h1.comp (contDiff_snd.mul contDiff_fst))
  · show ContDiff ℝ ∞ fun w : ℝ × ℝ => w.2 * w.1
    exact contDiff_snd.mul contDiff_fst
  · show ContDiff ℝ ∞ fun w : ℝ × ℝ => bandHeight w.1 + w.2 * bandBump w.1
    exact (h2.comp contDiff_fst).add (contDiff_snd.mul (h3.comp contDiff_fst))

/-- The parametrisation of the band model is injective on the rectangle. -/
theorem injOn_bandMap : InjOn bandMap bandRect := by
  rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨v, s⟩ ⟨hv, hs⟩ h
  have h0 : u * bandRho (t * u) / bandRho u = v * bandRho (s * v) / bandRho v := by
    simpa using congrArg (fun q : E3 => q 0) h
  have h1 : t * u = s * v := by simpa using congrArg (fun q : E3 => q 1) h
  have h2 : bandHeight u + t * bandBump u = bandHeight v + s * bandBump v := by
    simpa using congrArg (fun q : E3 => q 2) h
  rw [h1] at h0
  have h3 : u * bandRho v = v * bandRho u := by
    have ha := bandRho_pos (s * v)
    have hb := bandRho_pos u
    have hc := bandRho_pos v
    field_simp at h0
    exact h0
  have huv : u = v := by
    rcases eq_or_of_mul_bandRho_eq h3 with h4 | ⟨h4, h5, h6⟩
    · exact h4
    · rw [bandBump_eq_zero h4, bandBump_eq_zero h5, mul_zero, mul_zero, add_zero, add_zero] at h2
      have h7 : |u| = |v| :=
        abs_eq_of_bandHeight_eq (abs_le.2 ⟨hu.1, hu.2⟩) (abs_le.2 ⟨hv.1, hv.2⟩) h2
      rcases abs_eq_abs.1 h7 with h8 | h8
      · exact h8
      · rw [h8] at h6
        nlinarith [mul_self_nonneg v]
  subst huv
  rcases eq_or_ne u 0 with h4 | h4
  · subst h4
    have h5 := bandBump_pos (show |(0 : ℝ)| < 1 / 2 by norm_num)
    have h6 : t * bandBump 0 = s * bandBump 0 := by linarith
    rw [mul_right_cancel₀ h5.ne' h6]
  · rw [mul_right_cancel₀ h4 h1]

end Knot.SeifertAlgorithm
