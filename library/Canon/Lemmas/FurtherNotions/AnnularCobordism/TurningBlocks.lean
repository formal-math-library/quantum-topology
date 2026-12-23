/-
Vertical and turning strands.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Blocks

/-!
# Vertical and turning strands

The pieces of which pictures are made: a vertical strand, a strand that turns up and a strand that
turns down.

## Main definitions

* `FurtherNotions.AnnularCobordism.Block.strand`, `FurtherNotions.AnnularCobordism.Block.cup`,
  `FurtherNotions.AnnularCobordism.Block.cap`: the pieces.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

namespace Block

/-- A vertical strand. -/
def strand : Block where
  dom := 1
  cod := 1
  width _ _ := 1
  fn _ _ x := x - 1 / 2
  contDiff_width := contDiff_const
  contDiff_fn := (contDiff_snd.comp contDiff_snd).sub contDiff_const
  width_nonneg _ _ := zero_le_one
  mem_Ioo s t x h := by constructor <;> linarith
  regular s t x _ := by
    refine fderiv_ne_zero_of_hasDerivAt (w := (0, 1)) (d := 1) ?_ ?_ one_ne_zero
    · exact differentiableAt_snd.sub_const _
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).sub_const (1 / 2)
  exists_collar := ⟨1, one_pos, fun s t => by simp [sub_eq_zero]⟩

/-- At this width and squared radius a turning strand has `d` vertical strands in standard
place. -/
def IsEnd (d : ℕ) (ξ v : ℝ) : Prop := d = 0 ∧ ξ = 0 ∧ v < 0 ∨ d = 2 ∧ ξ = 1 ∧ v = 1 / 4

/-- At the level `t` the turning strand has the width `2 * ξ t` and the points `ξ t ± √(v t)`. -/
def turning (d c : ℕ) (ξ v : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (hv : ContDiff ℝ ∞ v) (h0 : ∀ t, 0 ≤ ξ t)
    (hlt : ∀ t, v t < ξ t - 1 / 4) (hreg : ∀ t, v t = 0 → deriv v t ≠ 0)
    (hend : ∃ ε : ℝ, 0 < ε ∧ ∀ t, (t < ε → IsEnd d (ξ t) (v t)) ∧
      (1 - ε < t → IsEnd c (ξ t) (v t))) : Block where
  dom := d
  cod := c
  width _ t := 2 * ξ t
  fn _ t x := (x - ξ t) ^ 2 - v t
  contDiff_width := contDiff_const.mul (hξ.comp contDiff_snd)
  contDiff_fn := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    exact (((contDiff_snd.comp contDiff_snd).sub (hξ.comp h1)).pow 2).sub (hv.comp h1)
  width_nonneg _ t := mul_nonneg zero_le_two (h0 t)
  mem_Ioo s t x h := by
    have h1 : (x - ξ t) ^ 2 < ξ t ^ 2 := by nlinarith [hlt t, sq_nonneg (ξ t - 1 / 2)]
    have h2 := abs_lt_of_sq_lt_sq h1 (h0 t)
    rw [abs_lt] at h2
    constructor <;> linarith
  regular s t x h := by
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2 - ξ q.1) ^ 2 - v q.1) (t, x) :=
      (((contDiff_snd.sub (hξ.comp contDiff_fst)).pow 2).sub
        (hv.comp contDiff_fst)).differentiable (by simp) _
    by_cases h1 : x - ξ t = 0
    · have h2 : v t = 0 := by simpa [h1] using h
      have key : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
          HasDerivAt (fun s : ℝ => f (t + s)) (deriv f t) 0 := fun f hf => by
        have := (hf.differentiable (by simp) (t + 0)).hasDerivAt.comp_const_add t 0
        rwa [add_zero] at this
      refine fderiv_ne_zero_of_hasDerivAt hd (w := (1, 0)) (d := -deriv v t) ?_
        (neg_ne_zero.2 (hreg t h2))
      have := (((key ξ hξ).const_sub x).fun_pow 2).fun_sub (key v hv)
      simpa [h1] using this
    · refine fderiv_ne_zero_of_hasDerivAt hd (w := (0, 1)) (d := 2 * (x - ξ t)) ?_
        (mul_ne_zero two_ne_zero h1)
      have := ((((hasDerivAt_id (0 : ℝ)).const_add x).sub_const (ξ t)).fun_pow 2).sub_const (v t)
      simpa using this
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := hend
    have key : ∀ {d : ℕ} {t : ℝ}, IsEnd d (ξ t) (v t) →
        2 * ξ t = d ∧ ∀ x, (x - ξ t) ^ 2 - v t = 0 ↔ ∃ i < d, x = i + 1 / 2 := by
      rintro d t (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · refine ⟨by simp [h1], fun x => ?_⟩
        simp only [not_lt_zero, false_and, exists_false, iff_false]
        nlinarith [sq_nonneg (x - ξ t)]
      · refine ⟨by simp [h1], fun x => ?_⟩
        rw [h1, h2]
        have e : (x - 1) ^ 2 - 1 / 4 = (x - 1 / 2) * (x - 3 / 2) := by ring
        rw [e, mul_eq_zero]
        constructor
        · rintro (h | h)
          · exact ⟨0, by norm_num, by push_cast; linarith⟩
          · exact ⟨1, by norm_num, by push_cast; linarith⟩
        · rintro ⟨i, hi, rfl⟩
          interval_cases i
          · left; norm_num
          · right; norm_num
    exact ⟨ε, hε, fun s t => ⟨fun ht => key ((h t).1 ht), fun ht => key ((h t).2 ht)⟩⟩

/-- The half width of a strand that turns up. -/
def cupWidth (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1)

/-- The squared radius of a strand that turns up at the level `1 / 2`. -/
def cupSq (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (32 * t - 17)) * (4 * t - 2) + Real.smoothTransition (32 * t - 17) / 4

/-- Up to the level `1 / 8` the strand that turns up has no width. -/
theorem cupWidth_of_le {t : ℝ} (h : t ≤ 1 / 8) : cupWidth t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From the level `1 / 4` on the strand that turns up has its full width. -/
theorem cupWidth_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : cupWidth t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Up to the level `17 / 32` the squared radius is a linear function. -/
theorem cupSq_of_le {t : ℝ} (h : t ≤ 17 / 32) : cupSq t = 4 * t - 2 := by
  rw [cupSq, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From the level `9 / 16` on the squared radius is `1 / 4`. -/
theorem cupSq_of_ge {t : ℝ} (h : 9 / 16 ≤ t) : cupSq t = 1 / 4 := by
  rw [cupSq, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The squared radius grows with the level. -/
theorem monotone_cupSq : Monotone cupSq := by
  intro a b hab
  have h1 := Real.smoothTransition.monotone (show 32 * a - 17 ≤ 32 * b - 17 by linarith)
  have h2 := Real.smoothTransition.le_one (32 * a - 17)
  have h3 := Real.smoothTransition.le_one (32 * b - 17)
  rcases le_total b (9 / 16) with hb | hb
  · unfold cupSq
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hab),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]
  · rw [cupSq_of_ge hb]
    rcases le_total a (9 / 16) with ha | ha
    · unfold cupSq
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha)]
    · exact (cupSq_of_ge ha).le

/-- The squared radius is at most `1 / 4`. -/
theorem cupSq_le (t : ℝ) : cupSq t ≤ 1 / 4 :=
  (monotone_cupSq (le_max_left t (9 / 16))).trans_eq (cupSq_of_ge (le_max_right _ _))

/-- Above the level `1 / 2` the squared radius is positive. -/
theorem cupSq_pos {t : ℝ} (h : 1 / 2 < t) : 0 < cupSq t := by
  have h1 : 0 < cupSq (min t (17 / 32)) := by
    rw [cupSq_of_le (min_le_right _ _)]
    have : 1 / 2 < min t (17 / 32) := lt_min h (by norm_num)
    linarith
  exact h1.trans_le (monotone_cupSq (min_le_left _ _))

/-- The half width of the strand that turns up is a smooth function. -/
theorem contDiff_cupWidth : ContDiff ℝ ∞ cupWidth :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The squared radius of the strand that turns up is a smooth function. -/
theorem contDiff_cupSq : ContDiff ℝ ∞ cupSq := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (32 * t - 17) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
    (h.div_const _)

/-- The strand that turns up stays inside its width. -/
theorem cupSq_lt (t : ℝ) : cupSq t < cupWidth t - 1 / 4 := by
  rcases lt_or_ge t (1 / 4) with h | h
  · rw [cupSq_of_le (by linarith)]
    have := Real.smoothTransition.nonneg (8 * t - 1)
    unfold cupWidth
    linarith
  · rw [cupWidth_of_ge h]
    linarith [cupSq_le t]

/-- The squared radius vanishes only at the level `1 / 2`. -/
theorem eq_half_of_cupSq_eq_zero {t : ℝ} (h : cupSq t = 0) : t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
  · rw [cupSq_of_le (by linarith)] at h
    linarith
  · exact h1
  · exact absurd h (cupSq_pos h1).ne'

/-- At the level `1 / 2` the squared radius has the derivative `4`. -/
theorem hasDerivAt_cupSq : HasDerivAt cupSq 4 (1 / 2) := by
  have h := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).sub_const 2
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 17 / 32 by norm_num)] with t ht
  exact cupSq_of_le ht.le

/-- A strand that turns up. -/
def cup : Block :=
  turning 0 2 cupWidth cupSq contDiff_cupWidth contDiff_cupSq
    (fun t => Real.smoothTransition.nonneg _) cupSq_lt
    (fun t h => by
      rw [eq_half_of_cupSq_eq_zero h, hasDerivAt_cupSq.deriv]
      exact four_ne_zero)
    ⟨1 / 8, by norm_num, fun t => ⟨fun ht => Or.inl ⟨rfl, cupWidth_of_le ht.le, by
        rw [cupSq_of_le (by linarith)]
        linarith⟩,
      fun ht => Or.inr ⟨rfl, cupWidth_of_ge (by linarith), cupSq_of_ge (by linarith)⟩⟩⟩

/-- A strand that turns down. -/
def cap : Block :=
  turning 2 0 (fun t => cupWidth (1 - t)) (fun t => cupSq (1 - t))
    (contDiff_cupWidth.comp (contDiff_const.sub contDiff_id))
    (contDiff_cupSq.comp (contDiff_const.sub contDiff_id))
    (fun t => Real.smoothTransition.nonneg _) (fun t => cupSq_lt _)
    (fun t h => by
      have h1 := eq_half_of_cupSq_eq_zero h
      have h2 : HasDerivAt (fun t => cupSq (1 - t)) (-4) t :=
        (h1 ▸ hasDerivAt_cupSq).comp_const_sub 1 t
      rw [h2.deriv]
      norm_num)
    ⟨1 / 8, by norm_num, fun t => ⟨fun ht => Or.inr ⟨rfl, cupWidth_of_ge (by linarith),
        cupSq_of_ge (by linarith)⟩,
      fun ht => Or.inl ⟨rfl, cupWidth_of_le (by linarith), by
        rw [cupSq_of_le (by linarith)]
        linarith⟩⟩⟩

end Block

end FurtherNotions.AnnularCobordism
