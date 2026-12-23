/-
The round unknot with the radial framing: its parallel copies are the concentric circles.
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# The round unknot with the radial framing

The unit circle `s ↦ (cos s, 0, sin s)` of the vertical plane `y = 0` is framed by its position
vectors. Its copy at the distance `ε` is the concentric circle of radius `R = 1 + ε`. At a height
`-1 < t < 1` there are four pairs of a point of the circle and a point of the copy, and the form
`(-1)^↓ d log (z - z')` is `t / (√(1 - t²) √(R² - t²)) dt` for each of them.

* `FurtherNotions.Concentric.radialRound`: the framed knot.
* `FurtherNotions.Concentric.copy_radialRound`: its copies are the concentric circles.
* `FurtherNotions.Concentric.isPair_iff`, `FurtherNotions.Concentric.not_isPair`: the pairs of a level.
* `FurtherNotions.Concentric.weight`, `FurtherNotions.Concentric.pairWeight_eq`: the form of a pair.
* `FurtherNotions.Concentric.isRegularLevel_iff`: the regular levels.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Concentric

open Kontsevich

/-- The radial field is nowhere tangent to the round circle. -/
theorem roundCurve_not_tangent (s c : ℝ) : roundCurve s ≠ c • deriv roundCurve s := by
  rw [(hasDerivAt_roundCurve s).deriv]
  intro h
  have e0 : Real.cos s = c * -Real.sin s := congrFun (congrArg WithLp.ofLp h) 0
  have e2 : Real.sin s = c * Real.cos s := congrFun (congrArg WithLp.ofLp h) 2
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : Real.sin s ^ 2 + Real.cos s ^ 2 = 0 := by
    calc Real.sin s ^ 2 + Real.cos s ^ 2
        = Real.sin s * (c * Real.cos s) + Real.cos s * (c * -Real.sin s) := by
          rw [← e2, ← e0]; ring
      _ = 0 := by ring
  rw [h1] at h2
  exact one_ne_zero h2

/-- The round unknot `s ↦ (cos s, 0, sin s)` with the radial framing: the vector of the framing at
a point of the circle is the position vector of that point. -/
def radialRound : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.withFraming roundUnknot (fun _ => roundCurve)
    (fun _ => contDiff_roundCurve) (fun _ => periodic_roundCurve)
    (fun _ s c => roundCurve_not_tangent s c)

/-- The position vectors of the round circle have length one. -/
theorem norm_roundCurve (s : ℝ) : ‖roundCurve s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [roundCurve, Real.norm_eq_abs, sq_abs]
  show Real.cos s ^ 2 + (0 : ℝ) ^ 2 + Real.sin s ^ 2 = 1
  have h := Real.sin_sq_add_cos_sq s
  linarith

/-- The copy of the round unknot at the distance `ε` along the radial framing is the concentric
circle of radius `1 + ε`. -/
theorem copy_radialRound (ε : ℝ) :
    preliminaryFramedIntegral.copy radialRound ε = fun s => (1 + ε) • roundCurve s := by
  funext s
  show roundCurve s + (ε / ‖roundCurve s‖) • roundCurve s = (1 + ε) • roundCurve s
  rw [norm_roundCurve, div_one, add_smul, one_smul]

/-- The height on the concentric circle. -/
theorem height_copy (ε : ℝ) :
    preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy radialRound ε) =
      fun s => (1 + ε) * Real.sin s := by
  rw [copy_radialRound]
  rfl

/-- The derivative of the height on the concentric circle. -/
theorem deriv_height_copy (ε s : ℝ) :
    deriv (preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy radialRound ε)) s =
      (1 + ε) * Real.cos s := by
  rw [height_copy]
  exact ((Real.hasDerivAt_sin s).const_mul _).deriv

/-- The height on the round circle. -/
theorem height_round : preliminaryFramedIntegral.height (radialRound.toFun 0) = Real.sin := rfl

/-- The derivative of the height on the round circle. -/
theorem deriv_height_round (s : ℝ) :
    deriv (preliminaryFramedIntegral.height (radialRound.toFun 0)) s = Real.cos s := by
  rw [height_round, Real.deriv_sin]

/-- The complex coordinate on the round circle. -/
theorem planar_round :
    preliminaryFramedIntegral.planar (radialRound.toFun 0) = fun s => ((Real.cos s : ℝ) : ℂ) := by
  funext s
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    rfl

/-- The complex coordinate on the concentric circle. -/
theorem planar_copy (ε : ℝ) :
    preliminaryFramedIntegral.planar (preliminaryFramedIntegral.copy radialRound ε) =
      fun s => (((1 + ε) * Real.cos s : ℝ) : ℂ) := by
  rw [copy_radialRound]
  funext s
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    show (1 + ε) * (0 : ℝ) = 0
    rw [mul_zero]

/-- The slope `dz / dt` of the round circle. -/
theorem slope_round (s : ℝ) :
    preliminaryFramedIntegral.slope (radialRound.toFun 0) s =
      ((-Real.sin s / Real.cos s : ℝ) : ℂ) := by
  unfold preliminaryFramedIntegral.slope
  rw [deriv_height_round, planar_round, ((Real.hasDerivAt_cos s).ofReal_comp).deriv]
  push_cast
  rfl

/-- The slope `dz / dt` of the concentric circle. -/
theorem slope_copy {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    preliminaryFramedIntegral.slope (preliminaryFramedIntegral.copy radialRound ε) s =
      ((-Real.sin s / Real.cos s : ℝ) : ℂ) := by
  have h : (1 + ε : ℂ) ≠ 0 := by
    have : (1 + ε : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  unfold preliminaryFramedIntegral.slope
  rw [deriv_height_copy, planar_copy,
    (((Real.hasDerivAt_cos s).const_mul (1 + ε)).ofReal_comp).deriv]
  push_cast
  rw [mul_div_mul_left _ _ h]

/-- The form `dt`-coefficient common to all four pairs at the height `t`:
`t / (√(1 - t²) √(R² - t²))`. -/
def weight (R t : ℝ) : ℝ := t / (halfChord t * (R * halfChord (t / R)))

/-- At a height between `-1` and `1` the pairs of a point of the round circle and a point of the
concentric circle are given by the choice of a half of each circle. -/
theorem isPair_iff {ε : ℝ} (hε : 0 < ε) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (q : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair radialRound ε t q ↔
      (q.1 = upFoot t ∨ q.1 = downFoot t) ∧
        (q.2 = upFoot (t / (1 + ε)) ∨ q.2 = downFoot (t / (1 + ε))) := by
  have hR : (0 : ℝ) < 1 + ε := by positivity
  have h1' : -1 < t / (1 + ε) := by
    rw [lt_div_iff₀ hR]
    linarith
  have h2' : t / (1 + ε) < 1 := by
    rw [div_lt_iff₀ hR]
    linarith
  unfold preliminaryFramedIntegral.IsPair
  rw [height_round, height_copy]
  constructor
  · rintro ⟨⟨h0, h2π⟩, ⟨h0', h2π'⟩, hs, hs'⟩
    refine ⟨eq_upFoot_or_eq_downFoot h0 h2π hs, eq_upFoot_or_eq_downFoot h0' h2π' ?_⟩
    rw [eq_div_iff hR.ne']
    linarith [hs']
  · have hu : (0 ≤ upFoot t ∧ upFoot t < 2 * Real.pi) ∧ Real.sin (upFoot t) = t :=
      ⟨⟨upFoot_nonneg h1, upFoot_lt_two_pi h2⟩, sin_upFoot h1.le h2.le⟩
    have hd : (0 ≤ downFoot t ∧ downFoot t < 2 * Real.pi) ∧ Real.sin (downFoot t) = t :=
      ⟨⟨(downFoot_pos h2).le, downFoot_lt_two_pi h1⟩, sin_downFoot h1.le h2.le⟩
    have hu' : (0 ≤ upFoot (t / (1 + ε)) ∧ upFoot (t / (1 + ε)) < 2 * Real.pi) ∧
        (1 + ε) * Real.sin (upFoot (t / (1 + ε))) = t :=
      ⟨⟨upFoot_nonneg h1', upFoot_lt_two_pi h2'⟩, by
        rw [sin_upFoot h1'.le h2'.le, mul_div_cancel₀ _ hR.ne']⟩
    have hd' : (0 ≤ downFoot (t / (1 + ε)) ∧ downFoot (t / (1 + ε)) < 2 * Real.pi) ∧
        (1 + ε) * Real.sin (downFoot (t / (1 + ε))) = t :=
      ⟨⟨(downFoot_pos h2').le, downFoot_lt_two_pi h1'⟩, by
        rw [sin_downFoot h1'.le h2'.le, mul_div_cancel₀ _ hR.ne']⟩
    rintro ⟨h | h, h' | h'⟩ <;> rw [h, h']
    · exact ⟨hu.1, hu'.1, hu.2, hu'.2⟩
    · exact ⟨hu.1, hd'.1, hu.2, hd'.2⟩
    · exact ⟨hd.1, hu'.1, hd.2, hu'.2⟩
    · exact ⟨hd.1, hd'.1, hd.2, hd'.2⟩

/-- At a height beyond the round circle there is no pair. -/
theorem not_isPair {ε t : ℝ} (h : 1 < |t|) (q : ℝ × ℝ) :
    ¬ preliminaryFramedIntegral.IsPair radialRound ε t q := by
  rintro ⟨-, -, hs, -⟩
  rw [height_round] at hs
  have := Real.abs_sin_le_one q.1
  rw [hs] at this
  linarith

/-- The weight of every pair at the height `t` is the same. -/
theorem pairWeight_eq {ε : ℝ} (hε : 0 < ε) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) {q : ℝ × ℝ}
    (hq : preliminaryFramedIntegral.IsPair radialRound ε t q) :
    preliminaryFramedIntegral.sign (radialRound.toFun 0) q.1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) q.2 *
          preliminaryFramedIntegral.pairForm radialRound ε q = (weight (1 + ε) t : ℂ) := by
  have hR : (0 : ℝ) < 1 + ε := by positivity
  have h1' : -1 < t / (1 + ε) := by
    rw [lt_div_iff₀ hR]
    linarith
  have h2' : t / (1 + ε) < 1 := by
    rw [div_lt_iff₀ hR]
    linarith
  have hx := halfChord_pos h1 h2
  have hy := halfChord_pos h1' h2'
  have hx2 := halfChord_sq h1.le h2.le
  have hy2 := halfChord_sq h1'.le h2'.le
  set x := halfChord t with hxdef
  set y := halfChord (t / (1 + ε)) with hydef
  have hlt : x ^ 2 < ((1 + ε) * y) ^ 2 := by
    rw [mul_pow, hy2, hx2, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
    nlinarith
  have hne : x - (1 + ε) * y ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h] at hlt
    exact lt_irrefl _ hlt
  have hne' : x + (1 + ε) * y ≠ 0 := by positivity
  unfold preliminaryFramedIntegral.sign preliminaryFramedIntegral.pairForm weight
  rw [deriv_height_round, deriv_height_copy, slope_round, slope_copy hε, planar_round, planar_copy,
    ← hxdef, ← hydef]
  rcases (isPair_iff hε h1 h2 q).1 hq with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;>
    simp only [cos_upFoot, cos_downFoot, sin_upFoot h1.le h2.le, sin_downFoot h1.le h2.le,
      sin_upFoot h1'.le h2'.le, sin_downFoot h1'.le h2'.le, ← hxdef, ← hydef]
  · rw [if_neg (not_lt.2 hx.le), if_neg (not_lt.2 (by positivity)), one_mul, one_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    congr 1
    field_simp
    ring
  · rw [if_neg (not_lt.2 hx.le), if_pos (by nlinarith), one_mul, neg_one_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_neg]
    congr 1
    rw [mul_neg, sub_neg_eq_add]
    field_simp
    ring
  · rw [if_pos (by linarith), if_neg (not_lt.2 (by positivity)), mul_one, neg_one_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_neg]
    have : -x - (1 + ε) * y ≠ 0 := by
      intro h
      apply hne'
      linarith
    congr 1
    field_simp
    ring
  · rw [if_pos (by linarith), if_pos (by nlinarith), neg_one_mul, neg_neg, one_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    have : -x + (1 + ε) * y ≠ 0 := by
      intro h
      apply hne
      linarith
    congr 1
    rw [mul_neg, sub_neg_eq_add]
    field_simp
    ring

/-- The regular levels of the round circle and a concentric circle of radius `1 + ε` are the
heights between `-(1 + ε)` and `1 + ε` other than `1` and `-1`. -/
theorem isRegularLevel_iff {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel radialRound ε t ↔
      (-(1 + ε) < t ∧ t < 1 + ε) ∧ t ≠ 1 ∧ t ≠ -1 := by
  have hR : (0 : ℝ) < 1 + ε := by positivity
  unfold preliminaryFramedIntegral.IsRegularLevel
  simp only [deriv_height_round, deriv_height_copy]
  simp only [height_round, height_copy]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, ⟨s', hs'⟩⟩, h⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := Real.neg_one_le_sin s
      rcases hs with hs | hs <;> nlinarith
    · have := Real.sin_le_one s'
      rcases hs' with hs' | hs' <;> nlinarith
    · rintro rfl
      exact (h (Real.pi / 2)).1 Real.sin_pi_div_two Real.cos_pi_div_two
    · rintro rfl
      refine (h (-(Real.pi / 2))).1 ?_ ?_
      · rw [Real.sin_neg, Real.sin_pi_div_two]
      · rw [Real.cos_neg, Real.cos_pi_div_two]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨-(Real.pi / 2), Or.inr ?_⟩, ⟨Real.pi / 2, Or.inr ?_⟩⟩, fun s => ⟨?_, ?_⟩⟩
    · rw [Real.sin_neg, Real.sin_pi_div_two]
      linarith
    · rw [Real.sin_pi_div_two]
      linarith
    · intro hs hc
      have h := Real.sin_sq_add_cos_sq s
      rw [hs, hc] at h
      rcases sq_eq_one_iff.1 (by linarith : t ^ 2 = 1) with h' | h'
      · exact h3 h'
      · exact h4 h'
    · intro hs hc
      have hc' : Real.cos s = 0 := by
        rcases mul_eq_zero.1 hc with h' | h'
        · exact absurd h' hR.ne'
        · exact h'
      have h := Real.sin_sq_add_cos_sq s
      rw [hc'] at h
      have h' : (t - (1 + ε)) * (t + (1 + ε)) = 0 := by
        rw [← hs]
        linear_combination (1 + ε) ^ 2 * h
      rcases mul_eq_zero.1 h' with h' | h' <;> linarith

end FurtherNotions.Concentric
