/-
Staircases with rounded corners.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Staircases with rounded corners

The pair `τ ↦ (stair a τ, stair b (τ + 1))` runs along a polygon with vertical and horizontal
edges and stops at every corner.  Composed with `τ ↦ τ - c cos (π τ)`, for a small `c > 0`, each
staircase starts to move a little before the corner and stops a little after the next one, so
that the velocity vanishes nowhere.  This file gives the properties of one such staircase and of
the pair at one corner.

## Main definitions and results

* `Grid.RoundStair.shift`: the change of parameter.
* `Grid.RoundStair.IsSmall`: how small `c` has to be, for steps of size at most `K`.
* `Grid.RoundStair.abs_sub_le`, `Grid.RoundStair.eq_moving`: a rounded staircase on the parts on
  which it rests, and on those on which it moves.
* `Grid.RoundStair.eq_of_moving_near`: far from the ends of a step, the other staircase rests.
* `Grid.RoundStair.eq_of_corner`: the pair passes a corner without meeting itself.
-/

open Real Set

open scoped ContDiff Real

namespace Grid.RoundStair

/-- The change of parameter that lets a staircase move before and after its corners. -/
noncomputable def shift (c τ : ℝ) : ℝ := τ - c * cos (π * τ)

/-- The rounding `c` is small enough for steps of size at most `K`. -/
def IsSmall (K c : ℝ) : Prop := 0 ≤ c ∧ c ≤ 1 / 8 ∧ smoothTransition (2 * c) * K < 1 / 4

/-- For every bound on the steps some positive rounding is small enough, with all smaller ones. -/
theorem exists_isSmall (K : ℝ) : ∃ c₀, 0 < c₀ ∧ ∀ c, 0 ≤ c → c ≤ c₀ → IsSmall K c := by
  have hf : Continuous fun c => smoothTransition (2 * c) * K :=
    (smoothTransition.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have h0 : smoothTransition (2 * 0) * K = 0 := by simp [smoothTransition.zero]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hf.tendsto 0).eventually (Iio_mem_nhds (show smoothTransition (2 * 0) * K < 1 / 4 by
      rw [h0]; norm_num)))
  refine ⟨min (ε / 2) (1 / 8), by positivity, fun c hc hc' => ⟨hc, hc'.trans (min_le_right _ _), ?_⟩⟩
  refine hball ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hc]
  linarith [hc'.trans (min_le_left _ _)]

theorem contDiff_shift : ContDiff ℝ ∞ fun p : ℝ × ℝ => shift p.1 p.2 :=
  contDiff_snd.sub (contDiff_fst.mul (contDiff_cos.comp (contDiff_const.mul contDiff_snd)))

theorem hasDerivAt_shift (c τ : ℝ) : HasDerivAt (shift c) (1 + c * π * sin (π * τ)) τ := by
  have h := (hasDerivAt_id τ).sub
    (((hasDerivAt_cos (π * τ)).comp τ ((hasDerivAt_id τ).const_mul π)).const_mul c)
  exact h.congr_deriv (by ring)

theorem abs_shift_sub_le {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) : |shift c τ - τ| ≤ c := by
  rw [shift, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc (abs_cos_le_one _)

theorem shift_zero (τ : ℝ) : shift 0 τ = τ := by simp [shift]

theorem shift_add_two_mul (c τ : ℝ) (m : ℤ) : shift c (τ + 2 * m) = shift c τ + 2 * m := by
  simp only [shift, show π * (τ + 2 * m) = π * τ + m * (2 * π) by ring, cos_add_int_mul_two_pi]
  ring

theorem shift_two_mul (c : ℝ) (q : ℤ) : shift c (2 * q) = 2 * q - c := by
  simp [shift, show π * (2 * (q : ℝ)) = (q : ℝ) * (2 * π) by ring, cos_int_mul_two_pi]

theorem shift_two_mul_add_one (c : ℝ) (q : ℤ) : shift c (2 * q + 1) = 2 * q + 1 + c := by
  simp only [shift, show π * (2 * (q : ℝ) + 1) = π + (q : ℝ) * (2 * π) by ring,
    cos_add_int_mul_two_pi, cos_pi]
  ring

theorem deriv_shift_pos {K c : ℝ} (hc : IsSmall K c) (τ : ℝ) : 0 < 1 + c * π * sin (π * τ) := by
  have h1 : c * π ≤ 1 / 2 := by nlinarith [hc.1, hc.2.1, pi_le_four, pi_pos]
  nlinarith [neg_one_le_sin (π * τ), mul_nonneg hc.1 pi_pos.le]

theorem strictMono_shift {K c : ℝ} (hc : IsSmall K c) : StrictMono (shift c) :=
  strictMono_of_deriv_pos fun τ => by
    rw [(hasDerivAt_shift c τ).deriv]
    exact deriv_shift_pos hc τ

/-- The values of the smooth transition at two points on the two sides of `0`, and left of `1`. -/
theorem smoothTransition_lt {u v : ℝ} (huv : u < v) (hv : 0 < v) (hv' : v ≤ 1) :
    smoothTransition u < smoothTransition v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [smoothTransition.zero_of_nonpos hu]
    exact smoothTransition.pos_of_pos hv
  · exact Real.smoothTransition_lt_of_lt hu.le hv' huv

theorem smoothTransition_mono {u v : ℝ} (huv : u ≤ v) (hv' : v ≤ 1) :
    smoothTransition u ≤ smoothTransition v := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  rcases le_or_gt v 0 with hv | hv
  · rw [smoothTransition.zero_of_nonpos hv, smoothTransition.zero_of_nonpos (huv.le.trans hv)]
  · exact (smoothTransition_lt huv hv hv').le

variable {K c τ σ : ℝ} {a b : ℤ → ℝ} {q : ℤ}

/-- On a part on which the staircase rests the rounded staircase stays near its value. -/
theorem abs_sub_le (ha : ∀ q, |a (q + 1) - a q| ≤ K) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) : |stair a (shift c τ) - a q| ≤ 1 / 4 := by
  obtain ⟨hc0, hc8, hcK⟩ := hc
  have hb := abs_le.1 (abs_shift_sub_le hc0 τ)
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha q)
  by_cases hg : 2 * (q : ℝ) ≤ shift c τ
  · rw [stair_eq a hg (by linarith [hτ.2]), add_sub_cancel_left, abs_mul,
      abs_of_nonneg (smoothTransition.nonneg _)]
    have h1 : smoothTransition (shift c τ - 2 * q - 1) ≤ smoothTransition (2 * c) :=
      smoothTransition_mono (by linarith [hτ.2]) (by linarith)
    nlinarith [mul_le_mul (ha q) h1 (smoothTransition.nonneg _) hK]
  · rw [stair_eq a (q := q - 1) (by push_cast; linarith [hτ.1]) (by push_cast; linarith),
      show (q - 1 + 1 : ℤ) = q by ring]
    have h0 := ha (q - 1)
    rw [show (q - 1 + 1 : ℤ) = q by ring] at h0
    rw [show ∀ x : ℝ, a (q - 1) + (a q - a (q - 1)) * x - a q =
        -((a q - a (q - 1)) * (1 - x)) from fun x => by ring, abs_neg, abs_mul,
      ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)]
    have h1 : smoothTransition (1 - (shift c τ - 2 * ((q - 1 : ℤ) : ℝ) - 1)) ≤
        smoothTransition (2 * c) :=
      smoothTransition_mono (by push_cast; linarith [hτ.1]) (by linarith)
    nlinarith [mul_le_mul h0 h1 (smoothTransition.nonneg _) hK]

/-- On a part on which the staircase moves the rounded staircase is one transition. -/
theorem eq_moving (hc : IsSmall K c) (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) :
    stair a (shift c τ) =
        a q + (a (q + 1) - a q) * smoothTransition (shift c τ - 2 * q - 1) ∧
      c ≤ shift c τ - 2 * q - 1 ∧ shift c τ - 2 * q - 1 ≤ 1 - c := by
  have h1 := (strictMono_shift hc).monotone hτ.1
  have h2 := (strictMono_shift hc).monotone hτ.2
  rw [shift_two_mul_add_one] at h1
  have e : shift c (2 * q + 2) = 2 * q + 2 - c := by
    rw [show 2 * (q : ℝ) + 2 = 2 * ((q + 1 : ℤ) : ℝ) by push_cast; ring, shift_two_mul]
  rw [e] at h2
  have hc0 := hc.1
  exact ⟨stair_eq a (by linarith) (by linarith), by linarith, by linarith⟩

/-- A rounded staircase does not turn back while it moves. -/
theorem injOn_moving (hc : IsSmall K c) (hd : a (q + 1) ≠ a q) :
    InjOn (fun τ => stair a (shift c τ)) (Icc (2 * (q : ℝ) + 1) (2 * q + 2)) := by
  intro s hs t ht h
  obtain ⟨es, s1, s2⟩ := eq_moving (a := a) hc hs
  obtain ⟨et, t1, t2⟩ := eq_moving (a := a) hc ht
  have hS : smoothTransition (shift c s - 2 * q - 1) = smoothTransition (shift c t - 2 * q - 1) :=
    mul_left_cancel₀ (sub_ne_zero.2 hd) (by linarith [es.symm.trans (h.trans et)])
  have hm := strictMono_shift hc
  rcases lt_trichotomy s t with hlt | heq | hlt
  · exact absurd hS (smoothTransition_lt_of_lt (hc.1.trans s1) (by linarith [hc.1])
      (by linarith [hm hlt])).ne
  · exact heq
  · exact absurd hS (smoothTransition_lt_of_lt (hc.1.trans t1) (by linarith [hc.1])
      (by linarith [hm hlt])).ne'

/-- The velocity of a rounded staircase that moves has the sign of its step. -/
theorem exists_hasDerivAt_moving (hc : IsSmall K c) (hc' : 0 < c) (hd : a (q + 1) ≠ a q)
    (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) :
    ∃ D, HasDerivAt (fun τ => stair a (shift c τ)) D τ ∧ 0 < (a (q + 1) - a q) * D := by
  obtain ⟨-, h1, h2⟩ := eq_moving (a := a) hc hτ
  have hS : 0 < deriv smoothTransition (shift c τ - 2 * q - 1) :=
    deriv_smoothTransition_pos (by linarith) (by linarith)
  refine ⟨_, (hasDerivAt_stair a (q := q) (by linarith) (by linarith)).comp τ
    (hasDerivAt_shift c τ), ?_⟩
  have h3 := mul_pos (mul_pos (mul_self_pos.2 (sub_ne_zero.2 hd)) hS) (deriv_shift_pos hc τ)
  linarith

/-- When the second staircase is far from both ends of its step, the first rests. -/
theorem eq_of_moving_near (hb : ∀ q, |b (q + 1) - b q| ≤ K) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (h1 : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q|)
    (h2 : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)|) :
    stair a (shift c τ) = a q ∧ HasDerivAt (fun τ => stair a (shift c τ)) 0 τ ∧
      τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) := by
  obtain ⟨e, -, -⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  obtain ⟨hc0, hc8, hcK⟩ := hc
  set u := shift c (τ + 1) - 2 * q - 1 with hu
  rw [e, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] at h1
  rw [e, show ∀ x : ℝ, b q + (b (q + 1) - b q) * x - b (q + 1) =
      -((b (q + 1) - b q) * (1 - x)) from fun x => by ring, abs_neg, abs_mul,
    ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)] at h2
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb q)
  have hu1 : 2 * c < u := by
    by_contra hle
    nlinarith [mul_le_mul (hb q) (smoothTransition_mono (not_lt.1 hle) (by linarith))
      (smoothTransition.nonneg u) hK]
  have hu2 : 2 * c < 1 - u := by
    by_contra hle
    nlinarith [mul_le_mul (hb q) (smoothTransition_mono (not_lt.1 hle) (by linarith))
      (smoothTransition.nonneg (1 - u)) hK]
  have hb1 := abs_le.1 (abs_shift_sub_le hc0 (τ + 1))
  have hb2 := abs_le.1 (abs_shift_sub_le hc0 τ)
  have hsum : shift c τ + shift c (τ + 1) = 2 * τ + 1 := by
    simp only [shift, show π * (τ + 1) = π * τ + π by ring, cos_add_pi]
    ring
  have g1 : 2 * (q : ℝ) < shift c τ := by linarith
  have g2 : shift c τ < 2 * q + 1 := by linarith
  refine ⟨stair_of_mem_Icc a g1.le g2.le, ?_, by linarith, by linarith⟩
  refine (hasDerivAt_const τ (a q)).congr_of_eventuallyEq ?_
  filter_upwards [((hasDerivAt_shift c τ).continuousAt).preimage_mem_nhds (Ioo_mem_nhds g1 g2)]
    with t ht using stair_of_mem_Icc a ht.1.le ht.2.le

/-- **A corner.**  The part before a corner and the part after it meet only in the corner; when
the corner is not rounded, this holds for two points of equal height. -/
theorem eq_of_corner (ha : ∀ q, |a (q + 1) - a q| ≤ K) (hb : ∀ q, |b (q + 1) - b q| ≤ K)
    (ha1 : 1 ≤ |a (q + 1) - a q|) (hb1 : 1 ≤ |b (q + 1) - b q|) (hc : IsSmall K c)
    (hz : 0 < c ∨ sin (π * τ) = sin (π * σ)) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (hx : stair a (shift c τ) = stair a (shift c σ))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) : τ = σ := by
  obtain ⟨ex, x1, x2⟩ := eq_moving (a := a) (q := q) hc hσ
  obtain ⟨ey, y1, y2⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  have hc0 := hc.1
  have hc8 := hc.2.1
  -- the second staircase has nearly finished its step at `τ`
  have hyn : |stair b (shift c (τ + 1)) - b (q + 1)| ≤ 1 / 4 := by
    rw [hy]
    exact abs_sub_le hb hc (q := q + 1)
      ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  rw [ey, show ∀ x : ℝ, b q + (b (q + 1) - b q) * x - b (q + 1) =
      -((b (q + 1) - b q) * (1 - x)) from fun x => by ring, abs_neg, abs_mul,
    ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)] at hyn
  have hu : 1 - (shift c (τ + 1) - 2 * q - 1) < 1 / 2 := by
    by_contra hle
    have := smoothTransition_mono (not_lt.1 hle) (by linarith)
    rw [smoothTransition_half] at this
    nlinarith [smoothTransition.nonneg (1 - (shift c (τ + 1) - 2 * q - 1))]
  -- the first has hardly begun its step at `σ`
  have hxn : |stair a (shift c σ) - a q| ≤ 1 / 4 := hx ▸ abs_sub_le ha hc hτ
  rw [ex, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] at hxn
  have hv : shift c σ - 2 * q - 1 < 1 / 2 := by
    by_contra hle
    have := smoothTransition_mono (not_lt.1 hle) (by linarith)
    rw [smoothTransition_half] at this
    nlinarith [smoothTransition.nonneg (shift c σ - 2 * q - 1)]
  have hb1 := abs_le.1 (abs_shift_sub_le hc0 (τ + 1))
  have hb2 := abs_le.1 (abs_shift_sub_le hc0 τ)
  have hb3 := abs_le.1 (abs_shift_sub_le hc0 σ)
  have hτ' : 2 * (q : ℝ) + 1 / 4 < τ := by linarith
  have hσ' : σ < 2 * (q : ℝ) + 7 / 4 := by linarith
  rcases hc0.eq_or_lt with rfl | hcpos
  · -- no rounding: both points lie at height zero, in the corner
    have hz' := hz.resolve_left (lt_irrefl _)
    have hp : 0 ≤ sin (π * τ) := by
      rw [← sin_sub_int_mul_two_pi _ q]
      apply sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [pi_pos, hτ.1, hτ.2]
    have hn : sin (π * σ) ≤ 0 := by
      rw [← sin_sub_int_mul_two_pi _ (q + 1)]
      apply sin_nonpos_of_nonpos_of_neg_pi_le <;> push_cast <;> nlinarith [pi_pos, hσ.1, hσ.2]
    have e1 : τ = 2 * q + 1 := by
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (show sin (π * τ) = 0 by linarith)
      have hk' : (k : ℝ) = τ := mul_right_cancel₀ pi_pos.ne' (hk.trans (mul_comm _ _))
      have h1 : 2 * q < k := by exact_mod_cast (show ((2 * q : ℤ) : ℝ) < k by push_cast; linarith)
      have h2 : k ≤ 2 * q + 1 := by
        exact_mod_cast (show (k : ℝ) ≤ ((2 * q + 1 : ℤ) : ℝ) by push_cast; linarith [hτ.2])
      rw [← hk', show k = 2 * q + 1 by omega]
      push_cast
      ring
    have e2 : σ = 2 * q + 1 := by
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (show sin (π * σ) = 0 by linarith)
      have hk' : (k : ℝ) = σ := mul_right_cancel₀ pi_pos.ne' (hk.trans (mul_comm _ _))
      have h1 : k < 2 * q + 2 := by
        exact_mod_cast (show (k : ℝ) < ((2 * q + 2 : ℤ) : ℝ) by push_cast; linarith)
      have h2 : 2 * q + 1 ≤ k := by
        exact_mod_cast (show ((2 * q + 1 : ℤ) : ℝ) ≤ k by push_cast; linarith [hσ.1])
      rw [← hk', show k = 2 * q + 1 by omega]
      push_cast
      ring
    rw [e1, e2]
  · by_contra hne
    have hlt : τ < σ := lt_of_le_of_ne (hτ.2.trans hσ.1) hne
    have e : stair a (shift c τ) =
        a q + (a (q + 1) - a q) * smoothTransition (shift c τ - 2 * q - 1) :=
      stair_eq a (by linarith) (by linarith [hτ.2])
    have hS := smoothTransition_lt (v := shift c σ - 2 * q - 1)
      (u := shift c τ - 2 * q - 1) (by linarith [strictMono_shift hc hlt]) (by linarith)
      (by linarith)
    refine hS.ne (mul_left_cancel₀ (a := a (q + 1) - a q) ?_ (by linarith [e.symm.trans (hx.trans ex)]))
    intro h0
    rw [h0] at ha1
    norm_num at ha1

end Grid.RoundStair
