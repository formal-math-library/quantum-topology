/-
A coupon in the sphere with an arc that turns.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereCouponGraph

/-!
# A coupon with an arc that turns

One arc joins the two places on the top base of a coupon in the sphere.  It is drawn as a closed
braid on two strands: it leaves the coupon along the left strand, turns under the page of the coupon
and comes back along the right strand.

## Main definitions

* `FurtherTheory.GraphHQFT.turnedLoop`: the ribbon graph.
-/

open DefectTQFT Set FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The side of the arc: `1` before its turn and `-1` after it. -/
def turnSide (t : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition (3 * t - 1)

/-- How far the arc has come: `t` before its turn and `1 - t` after it. -/
def turnRise (t : ℝ) : ℝ :=
  t + (1 - 2 * t) * Real.smoothTransition (3 * t - 1)

/-- The place of a point of the arc between the two strands, its distance from the middle being
`5 / 8 - s / 4` before and after the turn. -/
def turnPlace (s t : ℝ) : ℝ :=
  1 / 2 - (5 / 8 - s / 4) * turnSide t

/-- How far a point of the arc is around the braid: from `0` at the coupon to `1` under it, and a
little further at the turn. -/
def turnTime (s t : ℝ) : ℝ :=
  turnRise t + Real.smoothTransition (12 * turnRise t - 3) *
    (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t)

/-- The drawn arc. -/
def turnedArc (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint 2 (turnPlace q.1 q.2.1 - (q.2.2 / 8 : ℝ) * Complex.I)
    (7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime q.1 q.2.1)

/-- The drawn coupon: its lower edge is left of the strands and its upper edge over them. -/
def turnedCoupon (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint 2 ((AffineMap.lineMap (q.1 / 16 - 5 / 8) (7 / 4 * q.1 - 3 / 8)
    (Real.smoothTransition (3 * q.2.1 - 1)) : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
      (Real.pi / 4 * (1 - 2 * q.2.1))

theorem turnSide_one_sub (t : ℝ) : turnSide (1 - t) = -turnSide t := by
  rw [turnSide, turnSide, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring,
    Real.smoothTransition_one_sub]
  ring

theorem turnRise_one_sub (t : ℝ) : turnRise (1 - t) = turnRise t := by
  rw [turnRise, turnRise, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring,
    Real.smoothTransition_one_sub]
  ring

theorem turnTime_one_sub (s t : ℝ) : turnTime s (1 - t) = turnTime s t := by
  simp only [turnTime, turnRise_one_sub]

theorem turnSide_pos {t : ℝ} (h : t < 1 / 2) : 0 < turnSide t := by
  have := Real.smoothTransition_lt_half (x := 3 * t - 1) (by linarith)
  rw [turnSide]
  linarith

theorem antitone_turnSide : Antitone turnSide := fun t t' h => by
  have := Real.smoothTransition.monotone (show 3 * t - 1 ≤ 3 * t' - 1 by linarith)
  rw [turnSide, turnSide]
  linarith

theorem abs_turnSide_le (t : ℝ) : |turnSide t| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (3 * t - 1)
  have h₁ := Real.smoothTransition.le_one (3 * t - 1)
  rw [turnSide, abs_le]
  constructor <;> linarith

/-- The arc rises before its turn. -/
theorem turnRise_lt {t t' : ℝ} (h : t < t') (h' : t' ≤ 1 / 2) : turnRise t < turnRise t' := by
  have h₀ := Real.smoothTransition_lt_half (x := 3 * t - 1) (by linarith)
  have h₁ := antitone_turnSide h.le
  have h₂ : 0 ≤ turnSide t' := by
    rcases h'.eq_or_lt with rfl | h'
    · norm_num [turnSide, Real.smoothTransition_half]
    · exact (turnSide_pos h').le
  simp only [turnSide] at h₁ h₂
  simp only [turnRise]
  nlinarith

/-- The time grows with the rise. -/
theorem turnTime_lt {s s' t t' : ℝ} (hs : s' ≤ s) (hs' : s ≤ 2) (ht : turnRise t < turnRise t')
    (ht' : turnRise t' ≤ 1) : turnTime s t < turnTime s' t' := by
  have h₀ := Real.smoothTransition.nonneg (12 * turnRise t - 3)
  have h₁ := Real.smoothTransition.le_one (12 * turnRise t' - 3)
  have h₂ := Real.smoothTransition.monotone
    (show 12 * turnRise t - 3 ≤ 12 * turnRise t' - 3 by linarith)
  simp only [turnTime]
  set a := Real.smoothTransition (12 * turnRise t - 3)
  set b := Real.smoothTransition (12 * turnRise t' - 3)
  have h₃ : 0 ≤ (b - a) * (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t) :=
    mul_nonneg (by linarith) (by linarith)
  have h₄ : 0 ≤ b * ((s - s') / 48) := mul_nonneg (by linarith) (by linarith)
  have h₅ : 0 < (turnRise t' - turnRise t) * (1 - 11 / 12 * b) :=
    mul_pos (by linarith) (by linarith)
  linarith

theorem turnRise_eq (t : ℝ) : turnRise t = 1 / 2 - (1 / 2 - t) * turnSide t := by
  rw [turnRise, turnSide]
  ring

theorem mul_turnSide_nonneg (t : ℝ) : 0 ≤ (1 / 2 - t) * turnSide t := by
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · exact mul_nonneg (by linarith) (turnSide_pos h).le
  · simp
  · have := turnSide_pos (t := 1 - t) (by linarith)
    rw [turnSide_one_sub] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem turnRise_le (t : ℝ) : turnRise t ≤ 1 / 2 := by
  linarith [turnRise_eq t, mul_turnSide_nonneg t]

/-- The arc is drawn one to one. -/
theorem turn_injective {s t s' t' : ℝ} (hs : s ≤ 2) (hs' : s' ≤ 2)
    (h : (5 / 8 - s / 4) * turnSide t = (5 / 8 - s' / 4) * turnSide t')
    (ht : turnTime s t = turnTime s' t') : s = s' ∧ t = t' := by
  have key : ∀ {s t s' t' : ℝ}, s ≤ 2 → s' ≤ 2 →
      (5 / 8 - s / 4) * turnSide t = (5 / 8 - s' / 4) * turnSide t' →
      turnTime s t = turnTime s' t' → t < t' → ¬ t' ≤ 1 / 2 := by
    intro s t s' t' hs hs' h ht htt h'
    have h₁ := mul_pos (show 0 < 5 / 8 - s / 4 by linarith) (turnSide_pos (htt.trans_le h'))
    have h₂ : 0 < turnSide t' := (pos_iff_pos_of_mul_pos (h ▸ h₁)).1 (by linarith)
    have h₃ := antitone_turnSide htt.le
    have h₄ : s' ≤ s := by
      by_contra! hss
      nlinarith
    exact (turnTime_lt h₄ hs (turnRise_lt htt h') ((turnRise_le t').trans (by norm_num))).ne ht
  have key' : ∀ {s t s' t' : ℝ}, s ≤ 2 → s' ≤ 2 →
      (5 / 8 - s / 4) * turnSide t = (5 / 8 - s' / 4) * turnSide t' →
      turnTime s t = turnTime s' t' → ¬ t < t' := by
    intro s t s' t' hs hs' h ht htt
    have h' := lt_of_not_ge (key hs hs' h ht htt)
    have h₁ := turnSide_pos (t := 1 - t') (by linarith)
    rcases lt_or_ge t (1 / 2) with h₀ | h₀
    · have h₂ := turnSide_pos h₀
      rw [turnSide_one_sub] at h₁
      nlinarith
    · refine key (s := s') (t := 1 - t') (s' := s) (t' := 1 - t) hs' hs ?_ ?_ (by linarith)
        (by linarith)
      · rw [turnSide_one_sub, turnSide_one_sub]
        linarith
      · rw [turnTime_one_sub, turnTime_one_sub, ht]
  obtain rfl : t = t' :=
    le_antisymm (not_lt.1 (key' hs' hs h.symm ht.symm)) (not_lt.1 (key' hs hs' h ht))
  refine ⟨?_, rfl⟩
  by_cases h₀ : turnSide t = 0
  · have h₁ : turnRise t = 1 / 2 := by rw [turnRise_eq, h₀, mul_zero, sub_zero]
    have h₂ : Real.smoothTransition (12 * (1 / 2) - 3) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [turnTime, h₁, h₂] at ht
    linarith
  · linarith [mul_right_cancel₀ h₀ h]

/-- The time of the arc is bounded from below. -/
theorem lt_turnTime {s t r : ℝ} (hs : s ≤ 2) (hr : r ∈ Icc (0 : ℝ) 1) (ht : |1 / 2 - t| < r) :
    1 / 2 - r < turnTime s t := by
  have h₀ := Real.smoothTransition.nonneg (12 * turnRise t - 3)
  have h₁ := Real.smoothTransition.le_one (12 * turnRise t - 3)
  have h₂ : 1 / 2 - r < turnRise t := by
    have h := (le_abs_self _).trans_eq (abs_mul (1 / 2 - t) (turnSide t))
    have := mul_le_mul_of_nonneg_left (abs_turnSide_le t) (abs_nonneg (1 / 2 - t))
    linarith [turnRise_eq t]
  rw [turnTime]
  set a := Real.smoothTransition (12 * turnRise t - 3)
  have h₃ : 0 < 1 + (turnRise t + 5 / 8 - s / 4) / 12 - (1 / 2 - r) := by linarith [hr.1, hr.2]
  rcases h₀.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]
    exact h₂
  · nlinarith [mul_pos h h₃]

/-- The time of the arc is bounded from above. -/
theorem turnTime_lt_of_lt {s : ℝ} (hs : -(1 / 8) < s) (t : ℝ) : turnTime s t < 11 / 10 := by
  have h₀ := Real.smoothTransition.nonneg (12 * turnRise t - 3)
  have h₁ := Real.smoothTransition.le_one (12 * turnRise t - 3)
  have h₂ := turnRise_le t
  rw [turnTime]
  set a := Real.smoothTransition (12 * turnRise t - 3)
  nlinarith

/-- The radius and height of a point of the arc, and its angle. -/
theorem turnedArc_eq_cyl (q : ℝ × ℝ × ℝ) : turnedArc q = Braid.ClosedBraid.cyl
    (3 / 2 + (5 / 8 - q.1 / 4) * turnSide q.2.1, 0 + q.2.2 / 8)
      (7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime q.1 q.2.1) := by
  rw [turnedArc, spacePoint, Braid.ClosedBraid.pagePos]
  refine congrArg (Braid.ClosedBraid.cyl · _) (Prod.ext ?_ (by simp))
  simp [turnPlace]
  ring

/-- The arc is drawn with positive orientation. -/
theorem det_turnedArc_pos {s : ℝ} (hs : s ∈ Ioo (-(1 / 8) : ℝ) (9 / 8)) (t : ℝ) :
    0 < deriv (fun s => 3 / 2 + (5 / 8 - s / 4) * turnSide t) s *
        deriv (fun t => 7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime s t) t -
      deriv (fun t => 3 / 2 + (5 / 8 - s / 4) * turnSide t) t *
        deriv (fun s => 7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime s t) s := by
  have hpi := Real.pi_pos
  have hd (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) x).hasDerivAt
  have hd₀ (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
    Real.smoothTransition.monotone.deriv_nonneg
  set a := deriv Real.smoothTransition (3 * t - 1) with ha
  set b := deriv Real.smoothTransition (12 * turnRise t - 3)
  set c := Real.smoothTransition (12 * turnRise t - 3) with hc
  have h₁ : HasDerivAt turnSide (-6 * a) t :=
    ((((hd _).comp t (((hasDerivAt_id' t).const_mul 3).sub_const 1)).const_mul 2).const_sub
      1).congr_deriv (by ring)
  have h₂ : HasDerivAt turnRise (turnSide t + 3 * (1 - 2 * t) * a) t :=
    ((hasDerivAt_id' t).add ((((hasDerivAt_id' t).const_mul 2).const_sub 1).mul
      ((hd _).comp t (((hasDerivAt_id' t).const_mul 3).sub_const 1)))).congr_deriv (by
        simp [turnSide]
        ring)
  have h₃ : HasDerivAt (turnTime s) ((turnSide t + 3 * (1 - 2 * t) * a) *
      (1 - 11 / 12 * c + 12 * b * (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t))) t :=
    (h₂.add (((hd _).comp t ((h₂.const_mul 12).sub_const 3)).mul
      ((((h₂.add_const (5 / 8)).sub_const (s / 4)).div_const 12).const_add 1 |>.sub
        h₂))).congr_deriv (by
          simp
          ring)
  have h₄ : HasDerivAt (turnTime · t) (-c / 48) s :=
    ((((((hasDerivAt_id' s).div_const 4).const_sub (turnRise t + 5 / 8)).div_const 12).const_add
      1 |>.sub_const (turnRise t)).const_mul c |>.const_add (turnRise t)).congr_deriv (by ring)
  rw [(((((hasDerivAt_id' s).div_const 4).const_sub (5 / 8)).mul_const (turnSide t)).const_add
      (3 / 2)).deriv, ((h₃.const_mul (3 * Real.pi / 2)).const_sub (7 * Real.pi / 4)).deriv,
    ((h₁.const_mul (5 / 8 - s / 4)).const_add (3 / 2)).deriv,
    ((h₄.const_mul (3 * Real.pi / 2)).const_sub (7 * Real.pi / 4)).deriv]
  have hc₀ : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc₁ : c ≤ 1 := Real.smoothTransition.le_one _
  have hK : 0 < 1 - 11 / 12 * c +
      12 * b * (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t) := by
    have : 0 ≤ 12 * b * (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t) :=
      mul_nonneg (mul_nonneg (by norm_num) (hd₀ _)) (by linarith [turnRise_le t, hs.2])
    linarith
  set K := 1 - 11 / 12 * c + 12 * b * (1 + (turnRise t + 5 / 8 - s / 4) / 12 - turnRise t)
  have hw : 0 < 5 / 8 - s / 4 := by linarith [hs.2]
  have ht := mul_nonneg (hd₀ (3 * t - 1)) (mul_turnSide_nonneg t)
  suffices 0 < 3 * Real.pi / 8 * ((turnSide t ^ 2 + 6 * (a * ((1 / 2 - t) * turnSide t))) * K) +
      3 * Real.pi / 16 * ((5 / 8 - s / 4) * (a * c)) by linarith
  by_cases h₀ : turnSide t = 0
  · obtain rfl : t = 1 / 2 := by
      have : 3 * t - 1 = 1 / 2 := Real.smoothTransition_eq_half_iff.1 (by
        rw [turnSide] at h₀
        linarith)
      linarith
    have ha₀ : a = 2 := by
      rw [ha, show 3 * (1 / 2) - 1 = (1 / 2 : ℝ) by norm_num,
        Real.smoothTransition_hasDerivAt_half.deriv]
    have hc₀ : c = 1 := Real.smoothTransition.one_of_one_le (by norm_num [turnRise])
    rw [h₀, ha₀, hc₀]
    simp
    positivity
  · have := mul_nonneg (hd₀ (3 * t - 1)) hc₀
    have := sq_pos_of_ne_zero h₀
    positivity

theorem isBoxEmbedding_turnedArc :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (turnedArc q) := by
  have hpi := Real.pi_pos
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hρ : ∀ s ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), ∀ t, 0 < 3 / 2 + (5 / 8 - s / 4) * turnSide t := by
    intro s hs t
    have := abs_le.1 (abs_turnSide_le t)
    nlinarith [hs.1, hs.2]
  have ht {q : ℝ × ℝ × ℝ} (hq : q ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) ×ˢ Ioo (-(1 / 16) : ℝ) (17 / 16) ×ˢ
      (univ : Set ℝ)) : 1 / 2 - 9 / 16 < turnTime q.1 q.2.1 :=
    lt_turnTime (by linarith [hq.1.2]) (by norm_num)
      (abs_lt.2 ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩)
  refine isBoxEmbedding_bent turnedArc_eq_cyl (R := fun s t => 3 / 2 + (5 / 8 - s / 4) * turnSide t)
    (Z := fun _ _ => 0) (Θ := fun s t => 7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime s t) ?_
    contDiff_const ?_ (U := Ioo (-(1 / 8)) (9 / 8) ×ˢ Ioo (-(1 / 16)) (17 / 16) ×ˢ univ)
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)) ?_ ?_ (fun q hq => hρ _ hq.1 _)
    fun q hq => det_turnedArc_pos hq.1 _
  · unfold turnSide
    fun_prop
  · unfold turnTime turnRise
    fun_prop
  · rintro q ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩
  · intro q hq q' hq' e
    rw [turnedArc_eq_cyl, turnedArc_eq_cyl] at e
    obtain ⟨e, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl (hρ _ hq.1 _) (hρ _ hq'.1 _) e
    have h₀ := ht hq
    have h₀' := ht hq'
    have h₁ := turnTime_lt_of_lt hq.1.1 q.2.1
    have h₁' := turnTime_lt_of_lt hq'.1.1 q'.2.1
    simp only [Prod.mk.injEq] at e
    have hlt : (m : ℝ) < 1 := by nlinarith
    have hgt : (-1 : ℝ) < m := by nlinarith
    have hlt' : m < 1 := by exact_mod_cast hlt
    have hgt' : -1 < m := by exact_mod_cast hgt
    obtain rfl : m = 0 := by omega
    push_cast at hm
    obtain ⟨h, h'⟩ := turn_injective (by linarith [hq.1.2]) (by linarith [hq'.1.2])
      (by linarith [e.1]) (show turnTime q.1 q.2.1 = turnTime q'.1 q'.2.1 by nlinarith)
    exact Prod.ext h (Prod.ext h' (by linarith [e.2]))

/-- The radius and height of a point of the coupon, and its angle. -/
theorem turnedCoupon_eq_cyl (q : ℝ × ℝ × ℝ) : turnedCoupon q = Braid.ClosedBraid.cyl
    (2 - AffineMap.lineMap (q.1 / 16 - 5 / 8) (7 / 4 * q.1 - 3 / 8)
      (Real.smoothTransition (3 * q.2.1 - 1)), 0 + q.2.2 / 8) (Real.pi / 4 * (1 - 2 * q.2.1)) := by
  rw [turnedCoupon, spacePoint, Braid.ClosedBraid.pagePos]
  exact congrArg (Braid.ClosedBraid.cyl · _) (Prod.ext (by simp) (by simp))

theorem isBoxEmbedding_turnedCoupon :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (turnedCoupon q) := by
  have hpi := Real.pi_pos
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h₀ (t : ℝ) := Real.smoothTransition.nonneg (3 * t - 1)
  have h₁ (t : ℝ) := Real.smoothTransition.le_one (3 * t - 1)
  have hρ : ∀ s ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), ∀ t, 0 < 2 - AffineMap.lineMap (s / 16 - 5 / 8)
      (7 / 4 * s - 3 / 8) (Real.smoothTransition (3 * t - 1)) := by
    intro s hs t
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [hs.1, hs.2, h₀ t, h₁ t]
  refine isBoxEmbedding_bent turnedCoupon_eq_cyl (R := fun s t => 2 - AffineMap.lineMap
      (s / 16 - 5 / 8) (7 / 4 * s - 3 / 8) (Real.smoothTransition (3 * t - 1)))
    (Z := fun _ _ => 0) (Θ := fun _ t => Real.pi / 4 * (1 - 2 * t)) ?_ contDiff_const (by fun_prop)
    (U := Ioo (-(1 / 8)) (9 / 8) ×ˢ Ioo (-(1 / 16)) (17 / 16) ×ˢ univ)
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)) ?_ ?_ (fun q hq => hρ _ hq.1 _) fun q _ => ?_
  · simp only [AffineMap.lineMap_apply_ring']
    fun_prop
  · rintro q ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩
  · rintro ⟨s, t, z⟩ ⟨hs, ⟨b1, b2⟩, -⟩ ⟨s', t', z'⟩ ⟨hs', ⟨b1', b2'⟩, -⟩ e
    rw [turnedCoupon_eq_cyl, turnedCoupon_eq_cyl] at e
    obtain ⟨e, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl (hρ _ hs _) (hρ _ hs' _) e
    simp only [Prod.mk.injEq] at e hm b1 b2 b1' b2'
    have hlt : (m : ℝ) < 1 := by nlinarith
    have hgt : (-1 : ℝ) < m := by nlinarith
    have hlt' : m < 1 := by exact_mod_cast hlt
    have hgt' : -1 < m := by exact_mod_cast hgt
    obtain rfl : m = 0 := by omega
    push_cast at hm
    obtain rfl : t = t' := by nlinarith
    have h := e.1
    rw [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring'] at h
    obtain rfl : s = s' := by nlinarith [h₀ t]
    exact Prod.ext rfl (Prod.ext rfl (by linarith [e.2]))
  · set c := Real.smoothTransition (3 * q.2.1 - 1)
    have h : HasDerivAt (fun t : ℝ => Real.pi / 4 * (1 - 2 * t)) (-(Real.pi / 2)) q.2.1 :=
      ((((hasDerivAt_id' _).const_mul 2).const_sub 1).const_mul _).congr_deriv (by ring)
    have h' : (fun s : ℝ => 2 - AffineMap.lineMap (s / 16 - 5 / 8) (7 / 4 * s - 3 / 8) c) =
        fun s => 21 / 8 - c / 4 - (1 / 16 + 27 / 16 * c) * s := funext fun s => by
      rw [AffineMap.lineMap_apply_ring']
      ring
    rw [h.deriv, h', (((hasDerivAt_id' q.1).const_mul _).const_sub _).deriv, deriv_const, mul_zero,
      sub_zero, neg_mul_neg]
    have : 0 ≤ c := h₀ q.2.1
    positivity

/-- The arc continues the coupon at its lower end. -/
theorem turnedArc_start : ∃ δ > 0, ∀ s z t : ℝ, |t| < δ →
    turnedArc (s, t, z) = turnedCoupon (portPlace 2 0 s, 1 + 3 * t, z) := by
  refine ⟨1 / 12, by norm_num, fun s z t ht => ?_⟩
  obtain ⟨h₀, h₁⟩ := abs_lt.1 ht
  have h₂ : Real.smoothTransition (3 * t - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₃ : Real.smoothTransition (3 * (1 + 3 * t) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h₄ : turnRise t = t := by rw [turnRise, h₂, mul_zero, add_zero]
  have h₅ : turnTime s t = t := by
    rw [turnTime, h₄, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  have h := spacePoint_add_int_mul (n := 2) (turnPlace s t - (z / 8 : ℝ) * Complex.I)
    (Real.pi / 4 * (1 - 2 * (1 + 3 * t))) 1
  simp only [turnedArc, turnedCoupon, h₃, h₅, AffineMap.lineMap_apply_one]
  refine Eq.trans (congrArg (spacePoint 2 _) ?_) (h.trans (congrArg (spacePoint 2 · _) ?_))
  · push_cast
    ring
  · congr 2
    rw [turnPlace, turnSide, h₂, portPlace]
    norm_num
    ring

/-- The arc continues the coupon at its upper end. -/
theorem turnedArc_end : ∃ δ > 0, ∀ s z t : ℝ, |t| < δ →
    turnedArc (s, 1 + t, z) = turnedCoupon (portPlace 2 1 (1 - s), 1 - 3 * t, z) := by
  refine ⟨1 / 12, by norm_num, fun s z t ht => ?_⟩
  obtain ⟨h₀, h₁⟩ := abs_lt.1 ht
  have h₂ : Real.smoothTransition (3 * (1 + t) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h₃ : Real.smoothTransition (3 * (1 - 3 * t) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h₄ : turnRise (1 + t) = -t := by
    rw [turnRise, h₂]
    ring
  have h₅ : turnTime s (1 + t) = -t := by
    rw [turnTime, h₄, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  have h := spacePoint_add_int_mul (n := 2) (turnPlace s (1 + t) - (z / 8 : ℝ) * Complex.I)
    (Real.pi / 4 * (1 - 2 * (1 - 3 * t))) 1
  simp only [turnedArc, turnedCoupon, h₃, h₅, AffineMap.lineMap_apply_one]
  refine Eq.trans (congrArg (spacePoint 2 _) ?_) (h.trans (congrArg (spacePoint 2 · _) ?_))
  · push_cast
    ring
  · congr 2
    rw [turnPlace, turnSide, h₂, portPlace]
    norm_num
    ring

/-- The arc meets the coupon only in its ends. -/
theorem turnedArc_eq_imp {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : turnedArc p = turnedCoupon q) : p.2.1 = 0 ∨ p.2.1 = 1 := by
  have hpi := Real.pi_pos
  obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, -⟩ := hp
  obtain ⟨⟨c₀, c₁⟩, ⟨d₀, d₁⟩, -⟩ := hq
  have hc₀ := Real.smoothTransition.nonneg (3 * q.2.1 - 1)
  have hc₁ := Real.smoothTransition.le_one (3 * q.2.1 - 1)
  have hσ := abs_le.1 (abs_turnSide_le p.2.1)
  rw [turnedArc_eq_cyl, turnedCoupon_eq_cyl] at h
  obtain ⟨h, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl (by nlinarith) (by
    rw [AffineMap.lineMap_apply_ring']
    nlinarith) h
  by_contra! hne
  have h₀ : 0 < turnTime p.1 p.2.1 := by
    have h₀ := b₀.lt_of_ne' hne.1
    have h₁ := b₁.lt_of_ne hne.2
    simpa using lt_turnTime (r := 1 / 2) (by linarith) (by norm_num)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h₁ := turnTime_lt_of_lt (show -(1 / 8) < p.1 by linarith) p.2.1
  have hm' : 3 - 3 * turnTime p.1 p.2.1 + q.2.1 = 4 * m := by nlinarith
  have hlt : (m : ℝ) < 1 := by linarith
  have hgt : (-1 : ℝ) < m := by linarith
  have hlt' : m < 1 := by exact_mod_cast hlt
  have hgt' : -1 < m := by exact_mod_cast hgt
  obtain rfl : m = 0 := by omega
  push_cast at hm'
  have h := congrArg Prod.fst h
  simp only [Real.smoothTransition.zero_of_nonpos (show 3 * q.2.1 - 1 ≤ 0 by linarith),
    AffineMap.lineMap_apply_zero] at h
  nlinarith

/-- **A coupon with an arc that turns**: both ends of the arc are on the top base of the coupon. -/
def turnedLoop : RibbonGraph sphereBare.toCobordism where
  arcs := 1
  coupons := 1
  legs _ top := bif top then [(0, false), (0, true)] else []
  arc _ q := spaceSphere (turnedArc q)
  coupon _ q := spaceSphere (turnedCoupon q)
  isThick_arc r := by
    have h : {e | ∀ (c : Fin 1) top, (r, e) ∉
        (bif top then [(0, false), (0, true)] else [] : List (Fin 1 × Bool))} = ∅ :=
      eq_empty_of_forall_notMem fun e he => he 0 true (by
        obtain rfl := Subsingleton.elim r 0
        cases e <;> simp)
    exact h ▸ .of_isBoxEmbedding isBoxEmbedding_turnedArc
  isThick_coupon _ := .of_isBoxEmbedding isBoxEmbedding_turnedCoupon
  arc_eq_coupon _ top i := by
    cases top with
    | false => exact i.elim0
    | true =>
      obtain ⟨δ, hδ, h⟩ := turnedArc_start
      obtain ⟨δ', hδ', h'⟩ := turnedArc_end
      fin_cases i
      · exact ⟨δ, hδ, fun s _ z _ t ht => congrArg spaceSphere
          (by simpa [joint, RibbonGraphB.level] using h s z t ht)⟩
      · exact ⟨δ', hδ', fun s _ z _ t ht => congrArg spaceSphere
          (by simpa [joint, RibbonGraphB.level] using h' s z t ht)⟩
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_coupon r c p hp q hq h := by
    obtain rfl := Subsingleton.elim r 0
    rcases turnedArc_eq_imp hp hq (spaceSphere_injective h) with h | h
    · exact ⟨false, true, by simp, h⟩
    · exact ⟨true, true, by simp, h⟩
  end_notMem r e h := by
    obtain rfl := Subsingleton.elim r 0
    cases e <;> simpa using h 0 true

end FurtherTheory.GraphHQFT

end
