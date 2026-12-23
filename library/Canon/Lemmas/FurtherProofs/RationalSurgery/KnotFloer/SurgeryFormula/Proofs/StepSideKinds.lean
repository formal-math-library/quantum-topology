/-
The slight sides of the four kinds of steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSide

/-!
# The slight sides of the steps

Neighbouring strands of a step and of a twisted curve stay almost a slot apart.  On the seam the
strand of a step is at most `ξ + ζ` above its partner in the next step, in a bridge at most the
wiggle below it, and the same holds with a translate of the twisted curve at the end of a chain.

## Main results

* `KnotFloer.SurgeryFormula.stepLevel_gap`, `twistLevel_gap`: the gaps.
* `KnotFloer.SurgeryFormula.isStepSide_seam`, `isStepSide_seam_last`, `isStepSide_bridge`,
  `isStepSide_bridge_last`: the four sides.
-/

open Set Real
open scoped Real
open FloerAnalysis (turnSign)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

/-- The descent in two halves, down and then as much again: one in the middle, zero outside. -/
def plateauBump (θ : ℝ) : ℝ :=
  smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ

/-- It is between zero and one. -/
theorem plateauBump_mem (θ : ℝ) : plateauBump θ ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt θ (1 / 4) with h | h
  · rw [plateauBump, smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) h, sub_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [plateauBump, smoothStep_of_ge (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith)]
    exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- It is zero left of the descent and right of it. -/
theorem plateauBump_eq_zero {θ : ℝ} (h : θ ≤ -(1 / 2) ∨ 1 / 2 ≤ θ) : plateauBump θ = 0 := by
  rcases h with h | h
  · rw [plateauBump, smoothStep_of_le (by norm_num) h,
      smoothStep_of_le (by norm_num) (by linarith), sub_zero]
  · rw [plateauBump, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) h, sub_self]

variable {q : ℕ} {n : ℤ} {m a : ℕ} {ε b ξ ζ K : ℝ} {e κ : ℤ → ℝ} {p p' : ℕ} {i j r : ℤ} {θ : ℝ}

/-- The difference of two strands of two steps. -/
theorem stepLevel_sub :
    stepLevel q n m ε b ξ e κ p' j θ - stepLevel q n m ε b ξ e κ p i θ =
      (turnLevel q n ε j θ - turnLevel q n ε i θ) -
          plateauBump θ * (slotLevel q ε j - slotLevel q ε i)
        + plateauBump θ * (stepPlateau q ε e p' j - stepPlateau q ε e p i) +
        (p' * κ j - p * κ i) * stepBump θ - (p' * ξ - p * ξ) := by
  rw [stepLevel, stepLevel, plateauBump]
  ring

/-- The difference of a strand of a step and one of a twisted curve. -/
theorem twistLevel_sub_stepLevel (hq : 0 < q) (hp : p = a * q) (τ : ℝ) :
    twistLevel q n m a ε (b - p * ξ + τ) j θ - stepLevel q n m ε b ξ e κ p i θ =
      (turnLevel q n ε j θ - turnLevel q n ε i θ) + τ - p * κ i * stepBump θ -
        p * e (i - p) * plateauBump θ := by
  have hslot : slotLevel q ε (i - p) = slotLevel q ε i - a * (2 * π) := by
    rw [show ((p : ℕ) : ℤ) = (a : ℤ) * q by rw [hp]; push_cast; ring,
      show i - (a : ℤ) * q = i + (-(a : ℤ)) * q by ring, slotLevel_add_mul hq]
    push_cast
    ring
  rw [twistLevel, twistDescent, stepLevel, stepPlateau, plateauBump, hslot]
  ring

variable (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)

include hq hε hεq

/-- A convex combination of two differences, on both sides of the turn. -/
theorem le_blend {c D : ℝ} (hij : i < j) (hc : c ≤ ε) (hD : c ≤ D) :
    c ≤ (turnLevel q n ε j θ - turnLevel q n ε i θ) -
      plateauBump θ * (slotLevel q ε j - slotLevel q ε i) + plateauBump θ * D := by
  have hU := plateauBump_mem θ
  have hs := slotLevel_add_le hq hε hεq hij
  rcases le_or_gt θ (5 / 8) with h | h
  · rw [turnLevel_of_le h, turnLevel_of_le h]
    linarith [mul_le_mul_of_nonneg_left hD hU.1, mul_le_mul_of_nonneg_left
      (show c ≤ slotLevel q ε j - slotLevel q ε i by linarith) (sub_nonneg.2 hU.2)]
  · rw [plateauBump_eq_zero (Or.inr (by linarith))]
    linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hij]

/-- **Neighbours in a step.** -/
theorem stepLevel_gap (he : ∀ i, |e i| ≤ ζ) (hκ : ∀ i, κ i ∈ Icc 0 K) (k : ℤ) :
    ε - 2 * (p * ζ) - p * K ≤
      stepLevel q n m ε b ξ e κ p (k + 1) θ - stepLevel q n m ε b ξ e κ p k θ := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hK : 0 ≤ K := (hκ 0).1.trans (hκ 0).2
  have hB := stepBump_mem θ
  have h1 := mul_nonneg (mul_nonneg hp (hκ (k + 1)).1) hB.1
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hκ k).2 hp) hB.2 hB.1 (mul_nonneg hp hK)
  have hd : ε - 2 * (p * ζ) ≤ stepPlateau q ε e p (k + 1) - stepPlateau q ε e p k := by
    have hs := slotLevel_add_le hq hε hεq (show k - (p : ℤ) < k + 1 - p by omega)
    have hl := mul_le_mul_of_nonneg_left (abs_le.1 (he (k + 1 - p))).1 hp
    have hr := mul_le_mul_of_nonneg_left (abs_le.1 (he (k - p))).2 hp
    simp only [stepPlateau]
    linarith
  have hz : 0 ≤ p * ζ := mul_nonneg hp ((abs_nonneg _).trans (he 0))
  have := le_blend (n := n) (θ := θ) hq hε hεq (lt_add_one k) (by linarith) hd
  rw [stepLevel_sub]
  linarith

/-- **Neighbours in a twisted curve.** -/
theorem twistLevel_gap (k : ℤ) :
    ε ≤ twistLevel q n m a ε b (k + 1) θ - twistLevel q n m a ε b k θ := by
  have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq (lt_add_one k)
  simp only [twistLevel]
  linarith

variable (hξ : 0 < ξ) (hξζ : ξ < ζ)

include hξ hξζ

/-- **The side of consecutive steps on the seam.** -/
theorem isStepSide_seam (hp : (2 * p + 1) * ζ + ξ < ε) :
    IsStepSide
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) (p + 1))
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p)
      1 (r + p) (-(1 / 2)) (ξ + ζ) false := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have he : ∀ i, |(residueShift q r (-ζ) ζ) i| ≤ ζ := fun i =>
    abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  refine ⟨fun k θ => ?_, fun k θ => ?_, ?_⟩
  · have := le_blend (n := n) (θ := θ) (D := residueShift q r (-ζ) ζ (k - p)) hq hε hεq
      (lt_add_one k) (show -ζ ≤ ε by linarith [mul_nonneg hp0 hξ.le]) (abs_le.1 (he (k - p))).1
    rw [show turnSign false = 1 from rfl, one_mul, ← neg_sub, stepLevel_sub, stepPlateau,
      stepPlateau, show k + 1 - ((p + 1 : ℕ) : ℤ) = k - p by push_cast; ring]
    push_cast
    linarith
  · rw [show turnSign false = 1 from rfl, one_mul, turnStep, cond_false, stepLevel_sub, sub_self,
      sub_self, mul_zero, sub_zero, zero_add]
    refine lt_of_lt_of_le hξ ?_
    have hs := slotLevel_add_le hq hε hεq (show k - (p : ℤ) < k + 1 - p by omega)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (he (k - p))).2
      (show (0 : ℝ) ≤ p + 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (he (k + 1 - p))).1 hp0
    rw [stepPlateau, stepPlateau, show k + 1 - ((p + 1 : ℕ) : ℤ) = k - p by push_cast; ring]
    push_cast
    have := mul_nonneg (plateauBump_mem θ).1 (show (0 : ℝ) ≤ slotLevel q ε (k + 1 - p) - π +
      p * residueShift q r (-ζ) ζ (k + 1 - p) - (slotLevel q ε (k - p) - π +
        (p + 1) * residueShift q r (-ζ) ζ (k - p)) by linarith)
    linarith
  · rw [show turnSign false = 1 from rfl, one_mul, stepLevel_of_le le_rfl,
      stepLevel_of_le le_rfl]
    have hs := slotLevel_add_le hq hε hεq (lt_add_one (r + p))
    push_cast
    linarith [mul_nonneg hp0 hξ.le, mul_nonneg hp0 (hξ.trans hξζ).le]

/-- **The side at the end of the seam.** -/
theorem isStepSide_seam_last (hp : p = a * q) {τ : ℝ} (hτ : 0 < τ) (hpε : τ + p * ζ < ε) :
    IsStepSide (twistLevel q n m a ε (b - p * ξ - τ))
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p)
      0 (r + p) (-(1 / 2)) (p * ζ) true := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have he : ∀ i, |(residueShift q r (-ζ) ζ) i| ≤ ζ := fun i =>
    abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  have hb : ∀ i θ, |(p : ℝ) * residueShift q r (-ζ) ζ (i - p) * plateauBump θ| ≤ p * ζ := by
    intro i θ
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (plateauBump_mem θ).1]
    exact (mul_le_of_le_one_right (mul_nonneg hp0 (abs_nonneg _)) (plateauBump_mem θ).2).trans
      (mul_le_mul_of_nonneg_left (he _) hp0)
  have key : ∀ i j θ, turnSign true *
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p i θ -
        twistLevel q n m a ε (b - p * ξ - τ) j θ) =
      turnLevel q n ε j θ - turnLevel q n ε i θ - τ -
        p * residueShift q r (-ζ) ζ (i - p) * plateauBump θ := fun i j θ => by
    rw [show turnSign true = -1 from rfl, neg_one_mul, neg_sub,
      sub_eq_add_neg (b - p * ξ) τ, twistLevel_sub_stepLevel hq hp]
    ring
  refine ⟨fun k θ => ?_, fun k θ => ?_, ?_⟩
  · rw [add_zero, key]
    linarith [(abs_le.1 (hb k θ)).1]
  · rw [add_zero, key, turnStep, cond_true]
    linarith [(abs_le.1 (hb (k + -1) θ)).2,
      turnLevel_add_le (n := n) (θ := θ) hq hε hεq (show k + -1 < k by omega)]
  · rw [add_zero, key, plateauBump_eq_zero (Or.inl le_rfl)]
    linarith

variable (hζK : ζ < K)

include hζK

/-- **The side of consecutive steps of a bridge.** -/
theorem isStepSide_bridge (hp : ζ < ε) (hpK : (p + 1) * K + ξ < ε) :
    IsStepSide (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) (p + 1))
      (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p)
      0 r (-(11 / 16)) K true := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hb := residueShift_mem (q := q) (r := r) (lo := 0) (hi := K) ⟨by linarith, le_rfl⟩
    ⟨le_rfl, by linarith⟩
  refine ⟨fun k θ => ?_, fun k θ => ?_, ?_⟩
  · rw [show turnSign true = -1 from rfl, neg_one_mul, neg_sub, add_zero, stepLevel_sub, sub_self,
      sub_self, mul_zero, sub_zero, zero_add, stepPlateau, stepPlateau]
    have hs := slotLevel_add_le hq hε hεq
      (show k - ((p + 1 : ℕ) : ℤ) < k - p by push_cast; omega)
    have hB := stepBump_mem θ
    have h1 := mul_nonneg (plateauBump_mem θ).1
      (show (0 : ℝ) ≤ slotLevel q ε (k - p) - slotLevel q ε (k - (p + 1 : ℕ)) - ζ by linarith)
    have h2 := (mul_le_of_le_one_right (hb k).1 hB.2).trans (hb k).2
    push_cast at h1 ⊢
    linarith
  · rw [show turnSign true = -1 from rfl, neg_one_mul, neg_sub, turnStep, cond_true, add_zero,
      stepLevel_sub, stepPlateau, stepPlateau,
      show k - ((p + 1 : ℕ) : ℤ) = k + -1 - p by push_cast; ring]
    push_cast
    have hij : k + -1 < k := by omega
    have hB := stepBump_mem θ
    rcases le_or_gt θ (-(1 / 2)) with hθ | hθ
    · rw [plateauBump_eq_zero (Or.inl hθ)]
      have h1 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ p + 1 by linarith) (hb k).1) hB.1
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hb (k + -1)).2 hp0) hB.2 hB.1
        (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ K))
      linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hij]
    · rw [stepBump_of_ge (by linarith)]
      linarith [le_blend (n := n) (θ := θ) (c := ζ) (D := ζ) hq hε hεq hij hp.le le_rfl]
  · rw [show turnSign true = -1 from rfl, neg_one_mul, neg_sub, add_zero,
      stepLevel_of_le (by norm_num), stepLevel_of_le (by norm_num), stepBump_of_le le_rfl]
    push_cast
    linarith

/-- **The side at the end of a bridge.** -/
theorem isStepSide_bridge_last (hp : p = a * q) {τ : ℝ} (hτ : 0 < τ) (hτε : τ < ε) :
    IsStepSide (twistLevel q n m a ε (b - p * ξ + τ))
      (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p)
      0 r (-(11 / 16)) (p * K + p * ζ) false := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hz : (0 : ℝ) ≤ p * ζ := mul_nonneg hp0 (by linarith)
  have hb := residueShift_mem (q := q) (r := r) (lo := 0) (hi := K) ⟨by linarith, le_rfl⟩
    ⟨le_rfl, by linarith⟩
  have key : ∀ i j θ, turnSign false *
      (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p i θ -
        twistLevel q n m a ε (b - p * ξ + τ) j θ) =
      turnLevel q n ε i θ - turnLevel q n ε j θ - τ + p * residueShift q r K 0 i * stepBump θ +
        p * ζ * plateauBump θ := fun i j θ => by
    rw [show turnSign false = 1 from rfl, one_mul, ← neg_sub, twistLevel_sub_stepLevel hq hp]
    ring
  refine ⟨fun k θ => ?_, fun k θ => ?_, ?_⟩
  · rw [add_zero, key]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left (hb k).2 hp0) (stepBump_mem θ).2
      (stepBump_mem θ).1 (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ K)),
      mul_le_of_le_one_right hz (plateauBump_mem θ).2]
  · rw [add_zero, key, turnStep, cond_false]
    linarith [mul_nonneg (mul_nonneg hp0 (hb (k + 1)).1) (stepBump_mem θ).1,
      mul_nonneg hz (plateauBump_mem θ).1,
      turnLevel_add_le (n := n) (θ := θ) hq hε hεq (lt_add_one k)]
  · rw [add_zero, key, plateauBump_eq_zero (Or.inl (by norm_num)), stepBump_of_le le_rfl]
    linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
