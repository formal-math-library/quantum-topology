/-
Turning an upright ribbon over a plane curve.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Turning ribbons

A ribbon that stands upright over the graph of a function in the plane is turned into the plane by a
family of diffeomorphisms of space with compact support near the graph.

## Main definitions

* `FurtherNotions.KirbyErase.turn`: the family.

## Main results

* `FurtherNotions.KirbyErase.isSupportedFamily_turn`
-/

open Set Function Metric Complex RibbonGraphB Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- The position of a point of space in the plane across the graph of `ℓ - 4`, with the scale
`2 * ε` in the plane of the graph. -/
def across (ε : ℝ) (ℓ : ℝ → ℝ) (p : ℂ × ℝ) : ℂ :=
  ⟨2 * ε * (p.1.im + 4 - ℓ p.1.re), p.2⟩

/-- The point over the abscissa `x` with the position `ν` across the graph of `ℓ - 4`. -/
def ofAcross (ε : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) (ν : ℂ) : ℂ × ℝ :=
  (⟨x, ν.re / (2 * ε) - 4 + ℓ x⟩, ν.im)

/-- The angle by which the point with the abscissa `x` and the square distance `s` from the graph is
turned. -/
def turnAngle (ε r x s : ℝ) : ℝ :=
  Real.pi / 2 * ((1 - smoothStep 49 64 (x ^ 2)) * (1 - smoothStep (ε ^ 2) (r ^ 2) s))

/-- The points near the graph of `ℓ - 4` are turned about the graph. -/
def turn (ε r : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ofAcross ε ℓ p.1.re
    (exp ((t * turnAngle ε r p.1.re (normSq (across ε ℓ p)) : ℝ) * I) * across ε ℓ p)

variable {ε r : ℝ} {ℓ : ℝ → ℝ} {t x : ℝ} {p : ℂ × ℝ} {ν : ℂ}

/-- The point with a given position across the graph has this position. -/
theorem across_ofAcross (hε : ε ≠ 0) : across ε ℓ (ofAcross ε ℓ x ν) = ν := by
  refine Complex.ext ?_ rfl
  simp only [across, ofAcross]
  field_simp
  ring

/-- A point is determined by its abscissa and its position across the graph. -/
theorem ofAcross_across (hε : ε ≠ 0) : ofAcross ε ℓ p.1.re (across ε ℓ p) = p := by
  refine Prod.ext (Complex.ext rfl ?_) rfl
  simp only [across, ofAcross]
  field_simp
  ring

/-- The position across the graph is rotated. -/
theorem across_turn (hε : ε ≠ 0) : across ε ℓ (turn ε r ℓ t p) =
    exp ((t * turnAngle ε r p.1.re (normSq (across ε ℓ p)) : ℝ) * I) * across ε ℓ p :=
  across_ofAcross hε

/-- The square distance from the graph does not change. -/
theorem normSq_across_turn (hε : ε ≠ 0) :
    normSq (across ε ℓ (turn ε r ℓ t p)) = normSq (across ε ℓ p) := by
  rw [across_turn hε, normSq_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, one_mul]

/-- The maps of the family are composed by adding the times. -/
theorem turn_turn (hε : ε ≠ 0) (s : ℝ) :
    turn ε r ℓ s (turn ε r ℓ t p) = turn ε r ℓ (s + t) p := by
  rw [turn, normSq_across_turn hε, across_turn hε, ← mul_assoc, ← exp_add]
  show ofAcross ε ℓ p.1.re _ = _
  rw [turn]
  congr 3
  show (_ * turnAngle ε r p.1.re _ : ℝ) * I + _ = _
  push_cast
  ring

/-- At the time `0` nothing moves. -/
theorem turn_zero (hε : ε ≠ 0) : turn ε r ℓ 0 p = p := by
  rw [turn, zero_mul, ofReal_zero, zero_mul, exp_zero, one_mul, ofAcross_across hε]

/-- The position across the graph is a smooth function. -/
theorem contDiff_across (hℓ : ContDiff ℝ ∞ ℓ) : ContDiff ℝ ∞ (across ε ℓ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := imCLM.contDiff.comp contDiff_fst
  exact equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul
    ((h2.add contDiff_const).sub (hℓ.comp h1))).prodMk contDiff_snd)

/-- The point depends smoothly on its abscissa and its position across the graph. -/
theorem contDiff_ofAcross (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => ofAcross ε ℓ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
  exact (equivRealProdCLM.symm.contDiff.comp (contDiff_fst.prodMk
    (((h1.div_const _).sub contDiff_const).add (hℓ.comp contDiff_fst)))).prodMk h2

/-- At the distance `r` from the graph and beyond the angle is `0`. -/
theorem turnAngle_of_le {s : ℝ} (hε : 0 ≤ ε) (hr : ε < r) (hs : r ^ 2 ≤ s) :
    turnAngle ε r x s = 0 := by
  rw [turnAngle, smoothStep_of_ge (t := s) (by nlinarith) hs, sub_self, mul_zero, mul_zero]

/-- Where the angle is `0` nothing moves. -/
theorem turn_of_turnAngle (hε : ε ≠ 0) (h : turnAngle ε r p.1.re (normSq (across ε ℓ p)) = 0) :
    turn ε r ℓ t p = p := by
  rw [turn, h, mul_zero, ofReal_zero, zero_mul, exp_zero, one_mul, ofAcross_across hε]

/-- Points far from the graph do not move. -/
theorem turn_of_le (hε : 0 < ε) (hr : ε < r) (h : r ≤ ‖across ε ℓ p‖) : turn ε r ℓ t p = p :=
  turn_of_turnAngle hε.ne' (turnAngle_of_le hε.le hr (by
    rw [normSq_eq_norm_sq]
    nlinarith))

/-- **The turning family has compact support near the graph.** -/
theorem isSupportedFamily_turn (hε : 0 < ε) (hr : ε < r) (hℓ : ContDiff ℝ ∞ ℓ)
    {O : Set (ℂ × ℝ)} (hO : ∀ p, |p.1.re| ≤ 8 → ‖across ε ℓ p‖ ≤ r → p ∈ O) :
    IsSupportedFamily O (turn ε r ℓ) := by
  have hε' := hε.ne'
  have h1 : ContDiff ℝ ∞ (uncurry (turn ε r ℓ)) := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => across ε ℓ q.2 :=
      (contDiff_across hℓ).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.1.re :=
      reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => normSq (across ε ℓ q.2) := by
      simp only [normSq_eq_norm_sq]
      exact h2.norm_sq ℝ
    have h5 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ =>
        q.1 * turnAngle ε r q.2.1.re (normSq (across ε ℓ q.2)) :=
      contDiff_fst.mul (contDiff_const.mul
        ((contDiff_const.sub ((contDiff_smoothStep _ _).comp (h3.pow 2))).mul
          (contDiff_const.sub ((contDiff_smoothStep _ _).comp h4))))
    exact (contDiff_ofAcross hℓ).comp (h3.prodMk
      (((ofRealCLM.contDiff.comp h5).mul contDiff_const).cexp.mul h2))
  refine ⟨h1, fun p => turn_zero hε', ⟨fun t => turn ε r ℓ (-t),
    h1.comp (contDiff_fst.neg.prodMk contDiff_snd), fun t p =>
      ⟨(turn_turn hε' _).trans (by rw [neg_add_cancel, turn_zero hε']),
        (turn_turn hε' _).trans (by rw [add_neg_cancel, turn_zero hε'])⟩⟩,
    (fun q : ℝ × ℂ => ofAcross ε ℓ q.1 q.2) '' (Icc (-8) 8 ×ˢ closedBall 0 r),
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (contDiff_ofAcross hℓ).continuous, ?_,
    fun t p hp => ?_⟩
  · rintro _ ⟨⟨x, ν⟩, ⟨hx, hν⟩, rfl⟩
    refine hO _ (abs_le.2 hx) ?_
    rw [across_ofAcross hε']
    exact mem_closedBall_zero_iff.1 hν
  · rcases le_or_gt |p.1.re| 8 with h3 | h3
    · exact turn_of_le hε hr (not_le.1 fun h4 => hp ⟨(p.1.re, across ε ℓ p),
        ⟨abs_le.1 h3, mem_closedBall_zero_iff.2 h4⟩, ofAcross_across hε'⟩).le
    · refine turn_of_turnAngle hε' ?_
      rw [turnAngle, smoothStep_of_ge (t := p.1.re ^ 2) (by norm_num), sub_self, zero_mul,
        mul_zero]
      rw [← sq_abs]
      nlinarith

/-- **The turned ribbon.**  In the disc of radius `7` a ribbon that stands upright over the graph is
the image of a ribbon in the plane. -/
theorem turn_neg_one_mem_iff (hε : 0 < ε) (hr : ε < r) (hp : |p.1.re| ≤ 7) :
    (|(turn ε r ℓ (-1) p).2| ≤ ε ∧ (turn ε r ℓ (-1) p).1.im = -4 + ℓ p.1.re) ↔
      p.2 = 0 ∧ |p.1.im + 4 - ℓ p.1.re| ≤ 1 / 2 := by
  have h1 := across_turn (ε := ε) (r := r) (ℓ := ℓ) (t := -1) (p := p) hε.ne'
  have h2 := normSq_across_turn (ε := ε) (r := r) (ℓ := ℓ) (t := -1) (p := p) hε.ne'
  set p' := turn ε r ℓ (-1) p
  have hre : p'.1.re = p.1.re := rfl
  have hquarter : normSq (across ε ℓ p) ≤ ε ^ 2 → across ε ℓ p' = -I * across ε ℓ p := fun h => by
    have h3 : turnAngle ε r p.1.re (normSq (across ε ℓ p)) = Real.pi / 2 := by
      have h3 : p.1.re ^ 2 ≤ 49 := by nlinarith [abs_le.1 hp]
      rw [turnAngle, smoothStep_of_le (by norm_num) h3, smoothStep_of_le (by nlinarith) h]
      norm_num
    rw [h1, h3]
    congr 1
    have h4 : ((-1 * (Real.pi / 2) : ℝ) : ℂ) * I = -(Real.pi / 2 * I) := by
      push_cast
      ring
    rw [h4, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hL : (|p'.2| ≤ ε ∧ p'.1.im = -4 + ℓ p.1.re) ↔
      |(across ε ℓ p').im| ≤ ε ∧ (across ε ℓ p').re = 0 := by
    refine and_congr_right' ?_
    show _ ↔ 2 * ε * (p'.1.im + 4 - ℓ p.1.re) = 0
    rw [mul_eq_zero, or_iff_right (by positivity)]
    constructor <;> intro h <;> linarith
  have hR : (p.2 = 0 ∧ |p.1.im + 4 - ℓ p.1.re| ≤ 1 / 2) ↔
      (across ε ℓ p).im = 0 ∧ |(across ε ℓ p).re| ≤ ε := by
    refine and_congr_right' ?_
    show _ ↔ |2 * ε * (p.1.im + 4 - ℓ p.1.re)| ≤ ε
    rw [abs_mul, abs_of_pos (show 0 < 2 * ε by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hL, hR]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 := hquarter (by
      rw [← h2, normSq_apply, h4]
      nlinarith [abs_le.1 h3])
    rw [h5] at h3 h4
    simpa using And.intro h4 h3
  · rintro ⟨h3, h4⟩
    have h5 := hquarter (by
      rw [normSq_apply, h3]
      nlinarith [abs_le.1 h4])
    rw [h5]
    simpa using And.intro h4 h3

end FurtherNotions.KirbyErase

end
