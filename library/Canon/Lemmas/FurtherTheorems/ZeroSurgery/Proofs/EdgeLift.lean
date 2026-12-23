/-
The lift of a turned pair of sheets on the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# The lift of a turned pair on the edge

On the edge the angle between two sheets that climb in the bands, the second turned a little, is a
function of the suture function and of the side of the suture: it climbs from just below zero to
just above the number of copies, in the band on that side.

## Main definitions

* `FurtherTheorems.ZeroSurgery.bandStep`, `FurtherTheorems.ZeroSurgery.bandTurn`
* `FurtherTheorems.ZeroSurgery.edgeLift`

## Main results

* `FurtherTheorems.ZeroSurgery.deriv_edgeLift_pos`
-/

noncomputable section

open Set Real Canon Canon.Sutured
open scoped ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {δ ζ η o t : ℝ} {k l : ℕ}

/-- A smooth step from `-1` to `1` that is zero at zero and climbs for `|t| < δ / 2`. -/
def bandStep (δ t : ℝ) : ℝ := 2 * smoothTransition (t / δ + 1 / 2) - 1

/-- The step with its zero moved to the side `o` of the suture. -/
def bandTurn (δ o t : ℝ) : ℝ := (1 - o) * bandStep δ (t - δ / 32) + o * bandStep δ (t + δ / 32)

/-- The lift of a turned pair on the edge, as a function of the side and of the suture function. -/
def edgeLift (δ ζ η : ℝ) (k l : ℕ) (o t : ℝ) : ℝ :=
  k * bandClimb δ o t + l * bandClimb (2 * δ) o t + (ζ * bandTurn δ o t + η)

theorem contDiff_bandStep (δ : ℝ) : ContDiff ℝ ∞ (bandStep δ) :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.div_const δ).add contDiff_const))).sub contDiff_const

theorem monotone_bandStep (hδ : 0 < δ) : Monotone (bandStep δ) := fun a b hab =>
  sub_le_sub_right (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by gcongr)) two_pos.le) 1

theorem bandStep_neg (δ t : ℝ) : bandStep δ (-t) = -bandStep δ t := by
  have := smoothTransition_one_sub (t / δ + 1 / 2)
  rw [bandStep, bandStep, show -t / δ + 1 / 2 = 1 - (t / δ + 1 / 2) by ring, this]
  ring

theorem abs_bandStep_le (δ t : ℝ) : |bandStep δ t| ≤ 1 := by
  have h0 := smoothTransition.nonneg (t / δ + 1 / 2)
  have h1 := smoothTransition.le_one (t / δ + 1 / 2)
  rw [bandStep, abs_le]
  constructor <;> linarith

theorem bandStep_div (hδ : 0 < δ) : bandStep δ (δ / 32) = bandStep 1 (1 / 32) := by
  rw [bandStep, bandStep, div_one, div_right_comm, div_self hδ.ne']

theorem bandStep_one_pos : 0 < bandStep 1 (1 / 32) := by
  have h := smoothTransition_strictMonoOn (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 / 32 / 1 + 1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  have h2 := smoothTransition_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
  rw [bandStep]
  linarith

theorem hasDerivAt_bandStep (hδ : 0 < δ) (ht : |t| < δ / 2) :
    ∃ c > 0, HasDerivAt (bandStep δ) c t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h0 : 0 < t / δ + 1 / 2 := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ]
    linarith
  have h1' : t / δ + 1 / 2 < 1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hδ]
    linarith
  have hd := (((hasDerivAt_smoothTransition (t / δ + 1 / 2)).comp t
    (((hasDerivAt_id t).div_const δ).add_const (1 / 2))).const_mul 2).sub_const 1
  exact ⟨_, mul_pos two_pos (mul_pos (deriv_smoothTransition_pos h0 h1') (by positivity)), hd⟩

theorem contDiff_bandTurn (δ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandTurn δ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul ((contDiff_bandStep δ).comp
    (contDiff_snd.sub contDiff_const))).add
    (contDiff_fst.mul ((contDiff_bandStep δ).comp (contDiff_snd.add contDiff_const)))

theorem monotone_bandTurn (hδ : 0 < δ) (ho : o ∈ Icc (0 : ℝ) 1) : Monotone (bandTurn δ o) :=
  fun a b hab => add_le_add
    (mul_le_mul_of_nonneg_left (monotone_bandStep hδ (by linarith)) (by linarith [ho.2]))
    (mul_le_mul_of_nonneg_left (monotone_bandStep hδ (by linarith)) ho.1)

theorem contDiff_edgeLift (δ ζ η : ℝ) (k l : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => edgeLift δ ζ η k l p.1 p.2 :=
  ((contDiff_const.mul (contDiff_bandClimb δ)).add
    (contDiff_const.mul (contDiff_bandClimb (2 * δ)))).add
    ((contDiff_const.mul (contDiff_bandTurn δ)).add contDiff_const)

/-- The lift depends on the side in an affine way. -/
theorem edgeLift_eq (δ ζ η : ℝ) (k l : ℕ) (o t : ℝ) : edgeLift δ ζ η k l o t =
    (1 - o) * edgeLift δ ζ η k l 0 t + o * edgeLift δ ζ η k l 1 t := by
  simp only [edgeLift, bandClimb, bandTurn]
  ring

theorem monotone_edgeLift (hδ : 0 < δ) (hζ : 0 ≤ ζ) (η : ℝ) (k l : ℕ) (ho : o ∈ Icc (0 : ℝ) 1) :
    Monotone (edgeLift δ ζ η k l o) := fun _ _ hab =>
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (monotone_bandClimb hδ ho hab) k.cast_nonneg)
    (mul_le_mul_of_nonneg_left (monotone_bandClimb (by linarith) ho hab) l.cast_nonneg))
    (add_le_add_left (mul_le_mul_of_nonneg_left (monotone_bandTurn hδ ho hab) hζ) η)

/-- Below the climb on its side the lift is not positive. -/
theorem edgeLift_nonpos (hδ : 0 < δ) (hζ : 0 ≤ ζ) (hη : η ≤ ζ * bandStep 1 (1 / 32)) (k l : ℕ)
    (ho : o = 0 ∨ o = 1) (ht : t ≤ -(o * (δ / 4))) : edgeLift δ ζ η k l o t ≤ 0 := by
  have hstep : ∀ s, s ≤ -(δ / 32) → ζ * bandStep δ s + η ≤ 0 := fun s hs => by
    have := mul_le_mul_of_nonneg_left (monotone_bandStep hδ hs) hζ
    rw [bandStep_neg, bandStep_div hδ] at this
    linarith
  have hzero : ∀ {c w : ℝ}, 0 < w → c ≤ 0 → smoothTransition (c / w) = 0 := fun hw hc =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc hw.le)
  rcases ho with rfl | rfl
  · simp only [zero_mul, neg_zero] at ht
    simpa [edgeLift, bandClimb, bandTurn, hzero (show 0 < δ / 16 by linarith)
      (show t - δ / 16 ≤ 0 by linarith), hzero (show 0 < 2 * δ / 16 by linarith)
        (show t - 2 * δ / 16 ≤ 0 by linarith)] using hstep (t - δ / 32) (by linarith)
  · rw [one_mul] at ht
    simpa [edgeLift, bandClimb, bandTurn, hzero (show 0 < δ / 16 by linarith)
      (show t + δ / 8 ≤ 0 by linarith), hzero (show 0 < 2 * δ / 16 by linarith)
        (show t + 2 * δ / 8 ≤ 0 by linarith)] using hstep (t + δ / 32) (by linarith)

/-- Above the climb on its side the lift is at least the number of copies. -/
theorem le_edgeLift (hδ : 0 < δ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η) (k l : ℕ) (ho : o = 0 ∨ o = 1)
    (ht : (1 - o) * (δ / 4) ≤ t) : k + l ≤ edgeLift δ ζ η k l o t := by
  have hstep : ∀ s, 0 ≤ s → 0 ≤ ζ * bandStep δ s + η := fun s hs => by
    have h0 : 0 ≤ bandStep δ s := by
      have := monotone_bandStep hδ (show -s ≤ s by linarith)
      rw [bandStep_neg] at this
      linarith
    positivity
  have hone : ∀ {c w : ℝ}, 0 < w → w ≤ c → smoothTransition (c / w) = 1 := fun hw hc =>
    smoothTransition.one_of_one_le ((one_le_div hw).2 hc)
  rcases ho with rfl | rfl
  · rw [sub_zero, one_mul] at ht
    simpa [edgeLift, bandClimb, bandTurn, hone (show 0 < δ / 16 by linarith)
      (show δ / 16 ≤ t - δ / 16 by linarith), hone (show 0 < 2 * δ / 16 by linarith)
        (show 2 * δ / 16 ≤ t - 2 * δ / 16 by linarith)] using hstep (t - δ / 32) (by linarith)
  · rw [sub_self, zero_mul] at ht
    simpa [edgeLift, bandClimb, bandTurn, hone (show 0 < δ / 16 by linarith)
      (show δ / 16 ≤ t + δ / 8 by linarith), hone (show 0 < 2 * δ / 16 by linarith)
        (show 2 * δ / 16 ≤ t + 2 * δ / 8 by linarith)] using hstep (t + δ / 32) (by linarith)

/-- Where the lift is between zero and the number of copies the suture function is small. -/
theorem abs_lt_of_edgeLift_mem (hδ : 0 < δ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η)
    (hη' : η ≤ ζ * bandStep 1 (1 / 32)) (ho : o ∈ Icc (0 : ℝ) 1)
    (h : edgeLift δ ζ η k l o t ∈ Ioo (0 : ℝ) (k + l)) : |t| < δ / 4 := by
  have h0 : 0 ≤ 1 - o := by linarith [ho.2]
  obtain ⟨h1, h2⟩ := h
  rw [edgeLift_eq] at h1 h2
  rw [abs_lt]
  constructor <;> by_contra! hn
  · have e0 := mul_nonpos_of_nonneg_of_nonpos h0
      (edgeLift_nonpos hδ hζ hη' k l (.inl rfl) (t := t) (by linarith))
    have e1 := mul_nonpos_of_nonneg_of_nonpos ho.1
      (edgeLift_nonpos hδ hζ hη' k l (.inr rfl) (t := t) (by linarith))
    linarith
  · have e0 := mul_le_mul_of_nonneg_left
      (le_edgeLift hδ hζ hη k l (.inl rfl) (t := t) (by linarith)) h0
    have e1 := mul_le_mul_of_nonneg_left
      (le_edgeLift hδ hζ hη k l (.inr rfl) (t := t) (by linarith)) ho.1
    linarith

/-- In the band the lift climbs with positive slope. -/
theorem deriv_edgeLift_pos (hδ : 0 < δ) (hζ : 0 < ζ) (η : ℝ) (k l : ℕ) (ho : o = 0 ∨ o = 1)
    (ht : |t| ≤ δ / 4) : 0 < deriv (edgeLift δ ζ η k l o) t := by
  have hoI : o ∈ Icc (0 : ℝ) 1 := by rcases ho with rfl | rfl <;> simp
  have hclimb : ∀ {d : ℝ}, 0 < d → HasDerivAt (bandClimb d o) (deriv (bandClimb d o) t) t ∧
      0 ≤ deriv (bandClimb d o) t := fun {d} hd => by
    have hc : ContDiff ℝ ∞ (bandClimb d o) :=
      (contDiff_bandClimb d).comp (contDiff_const.prodMk contDiff_id)
    exact ⟨(hc.differentiable (by simp) t).hasDerivAt, (monotone_bandClimb hd hoI).deriv_nonneg⟩
  obtain ⟨h1, h1'⟩ := hclimb hδ
  obtain ⟨h2, h2'⟩ := hclimb (show 0 < 2 * δ by linarith)
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨c, hc, h3⟩ : ∃ c > 0, HasDerivAt (bandTurn δ o) c t := by
    rcases ho with rfl | rfl
    · obtain ⟨c, hc, h⟩ := hasDerivAt_bandStep hδ (t := t - δ / 32)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact ⟨c, hc, (h.comp_sub_const t (δ / 32)).congr_of_eventuallyEq (.of_forall fun s => by
        simp [bandTurn])⟩
    · obtain ⟨c, hc, h⟩ := hasDerivAt_bandStep hδ (t := t + δ / 32)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact ⟨c, hc, (h.comp_add_const t (δ / 32)).congr_of_eventuallyEq (.of_forall fun s => by
        simp [bandTurn])⟩
  have h : HasDerivAt (edgeLift δ ζ η k l o) _ t :=
    ((h1.const_mul (k : ℝ)).add (h2.const_mul (l : ℝ))).add ((h3.const_mul ζ).add_const η)
  rw [h.deriv]
  positivity

end FurtherTheorems.ZeroSurgery

end
