/-
Continuous families of motions of the line which carry given points along segments.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Motions of the line

Let `α (t, ·)` and `β (t, ·)` be continuous families of increasing maps of an interval
`[-ℓ, ℓ]` into `(-1, 1)`.  A motion of the line which fixes all points outside of `(-1, 1)` carries
`α (t, x)` to `β (t, x)` along a segment, for all `x` at once and continuously in `t`.

## Main results

* `FurtherTheory.HandleSlide.exists_lineMove`: the motion.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace FurtherTheory.HandleSlide

variable {T : Type*} [TopologicalSpace T]

/-- The inverses of a continuous family of increasing bijections of the line are a continuous
family. -/
theorem exists_inverse {F : T × ℝ → ℝ} (hF : Continuous F) (hm : ∀ t, StrictMono fun x => F (t, x))
    (hs : ∀ t, Surjective fun x => F (t, x)) :
    ∃ G : C(T × ℝ, ℝ), (∀ t x, G (t, F (t, x)) = x) ∧ ∀ t x, F (t, G (t, x)) = x := by
  choose G hG using hs
  refine ⟨⟨fun p => G p.1 p.2, OrderTopology.continuous_iff.2 fun b => ⟨?_, ?_⟩⟩,
    fun t x => (hm t).injective (hG t _), hG⟩
  · have : (fun p : T × ℝ => G p.1 p.2) ⁻¹' Ioi b = {p | F (p.1, b) < p.2} := ext fun p => by
      show b < G p.1 p.2 ↔ F (p.1, b) < p.2
      rw [← (hm p.1).lt_iff_lt]
      exact iff_of_eq (congrArg _ (hG p.1 p.2))
    rw [this]
    exact isOpen_lt (by fun_prop) continuous_snd
  · have : (fun p : T × ℝ => G p.1 p.2) ⁻¹' Iio b = {p | p.2 < F (p.1, b)} := ext fun p => by
      show G p.1 p.2 < b ↔ p.2 < F (p.1, b)
      rw [← (hm p.1).lt_iff_lt]
      exact iff_of_eq (congrArg (· < _) (hG p.1 p.2))
    rw [this]
    exact isOpen_lt continuous_snd (by fun_prop)

/-- A number is the sum of its parts in the five intervals bounded by `-1`, `-ℓ`, `ℓ` and `1`. -/
theorem sum_pieces {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) (x : ℝ) :
    max (-ℓ) (min ℓ x) + max 0 (min x 1 - ℓ) - max 0 (min (-x) 1 - ℓ) +
      (max 0 (x - 1) + min 0 (x + 1)) = x := by
  grind

/-- A continuous family of increasing maps of an interval into `(-1, 1)` extends to the line by
increasing maps which fix all points outside of `(-1, 1)`. -/
theorem exists_extension {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) (α : C(T × ℝ, ℝ))
    (hm : ∀ t, StrictMonoOn (fun x => α (t, x)) (Icc (-ℓ) ℓ)) (hl : ∀ t, -1 < α (t, -ℓ))
    (hr : ∀ t, α (t, ℓ) < 1) :
    ∃ F : C(T × ℝ, ℝ), (∀ t, StrictMono fun x => F (t, x)) ∧ (∀ t x, 1 ≤ |x| → F (t, x) = x) ∧
      ∀ t, ∀ x ∈ Icc (-ℓ) ℓ, F (t, x) = α (t, x) := by
  let c : ℝ → ℝ := fun x => max (-ℓ) (min ℓ x)
  let s : ℝ → ℝ := fun x => max 0 (min x 1 - ℓ) / (1 - ℓ)
  let e : ℝ → ℝ := fun x => max 0 (x - 1) + min 0 (x + 1)
  have hℓ : 0 < 1 - ℓ := by linarith
  have hc : ∀ {x y}, x ≤ y → c x ≤ c y := fun h => max_le_max le_rfl (min_le_min le_rfl h)
  have hcm : ∀ x, c x ∈ Icc (-ℓ) ℓ := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs : ∀ {x y}, x ≤ y → s x ≤ s y := fun h => div_le_div_of_nonneg_right
    (max_le_max le_rfl (sub_le_sub_right (min_le_min h le_rfl) _)) hℓ.le
  have he : ∀ {x y}, x ≤ y → e x ≤ e y := fun h =>
    add_le_add (max_le_max le_rfl (by linarith)) (min_le_min le_rfl (by linarith))
  have s0 : ∀ x, x ≤ ℓ → s x = 0 := fun x h => by
    simp only [s]
    rw [min_eq_left (h.trans h1.le), max_eq_left (by linarith), zero_div]
  have s1 : ∀ x, 1 ≤ x → s x = 1 := fun x h => by
    simp only [s]
    rw [min_eq_right h, max_eq_right hℓ.le, div_self hℓ.ne']
  -- a point is determined by its shares
  have hsum : ∀ x, c x + (1 - ℓ) * s x - (1 - ℓ) * s (-x) + e x = x := fun x => by
    simp only [c, s, e, mul_div_cancel₀ _ hℓ.ne']
    exact sum_pieces h0 h1 x
  let F : T → ℝ → ℝ := fun t x =>
    α (t, c x) + (1 - α (t, ℓ)) * s x - (1 + α (t, -ℓ)) * s (-x) + e x
  have hF : ∀ t, StrictMono (F t) := fun t x y h => by
    have a1 := (hm t).monotoneOn (hcm x) (hcm y) (hc h.le)
    have a2 := mul_le_mul_of_nonneg_left (hs h.le) (sub_pos.2 (hr t)).le
    have a3 := mul_le_mul_of_nonneg_left (hs (neg_le_neg h.le))
      (by linarith [hl t] : 0 ≤ 1 + α (t, -ℓ))
    have a4 := he h.le
    by_contra hlt
    have hle : F t y ≤ F t x := not_lt.1 hlt
    simp only [F] at hle
    have b1 : c x = c y := (hm t).injOn (hcm x) (hcm y) (le_antisymm a1 (by linarith))
    have b2 : s x = s y := mul_left_cancel₀ (sub_pos.2 (hr t)).ne' (le_antisymm a2 (by linarith))
    have b3 : s (-y) = s (-x) :=
      mul_left_cancel₀ (by linarith [hl t] : 0 < 1 + α (t, -ℓ)).ne' (le_antisymm a3 (by linarith))
    have b4 : e x = e y := le_antisymm a4 (by linarith)
    have hx := hsum x
    rw [b1, b2, ← b3, b4, hsum y] at hx
    exact h.ne hx.symm
  refine ⟨⟨fun p => F p.1 p.2, by simp only [F, c, s, e]; fun_prop⟩, hF, fun t x hx => ?_,
    fun t x hx => ?_⟩
  · show F t x = x
    rcases le_abs.1 hx with h | h
    · have e1 : c x = ℓ := by
        simp only [c]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have e2 : e x = x - 1 := by
        simp only [e]; rw [max_eq_right (by linarith), min_eq_left (by linarith), add_zero]
      simp only [F]
      rw [e1, s1 x h, s0 (-x) (by linarith), e2]
      ring
    · have e1 : c x = -ℓ := by
        simp only [c]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have e2 : e x = x + 1 := by
        simp only [e]; rw [max_eq_left (by linarith), min_eq_right (by linarith), zero_add]
      simp only [F]
      rw [e1, s0 x (by linarith), s1 (-x) h, e2]
      ring
  · show F t x = α (t, x)
    have e1 : c x = x := by simp only [c]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have e2 : e x = 0 := by
      simp only [e]
      rw [max_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hx.1]), add_zero]
    simp only [F]
    rw [e1, s0 x hx.2, s0 (-x) (by linarith [hx.1]), e2]
    ring

/-- **A motion of the line** which fixes all points outside of `(-1, 1)` and carries `α (t, x)` to
`β (t, x)` along a segment, for all `x` in an interval. -/
theorem exists_lineMove {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) (α β : C(T × ℝ, ℝ))
    (hα : ∀ t, StrictMonoOn (fun x => α (t, x)) (Icc (-ℓ) ℓ))
    (hβ : ∀ t, StrictMonoOn (fun x => β (t, x)) (Icc (-ℓ) ℓ))
    (hαl : ∀ t, -1 < α (t, -ℓ)) (hαr : ∀ t, α (t, ℓ) < 1) (hβl : ∀ t, -1 < β (t, -ℓ))
    (hβr : ∀ t, β (t, ℓ) < 1) :
    ∃ f : C(I × T × ℝ, ℝ), (∀ u t, Bijective fun x => f (u, t, x)) ∧
      (∀ u t x, 1 ≤ |x| → f (u, t, x) = x) ∧ (∀ t x, f (0, t, x) = x) ∧
      ∀ u t, ∀ x ∈ Icc (-ℓ) ℓ, f (u, t, α (t, x)) = α (t, x) + u * (β (t, x) - α (t, x)) := by
  obtain ⟨A, hA, hA1, hAα⟩ := exists_extension h0 h1 α hα hαl hαr
  obtain ⟨B, hB, hB1, hBβ⟩ := exists_extension h0 h1 β hβ hβl hβr
  have hsurj : ∀ {F : ℝ → ℝ}, Continuous F → (∀ x, 1 ≤ |x| → F x = x) → Surjective F :=
    fun hF h => hF.surjective
      (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun x hx =>
        (h x (hx.trans (le_abs_self x))).symm))
      (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot (-1)).mono fun x hx =>
        (h x ((le_neg_of_le_neg hx).trans (neg_le_abs x))).symm))
  obtain ⟨G, hG, hG'⟩ := exists_inverse A.continuous hA fun t => hsurj (by fun_prop) (hA1 t)
  refine ⟨⟨fun p => p.2.2 + p.1 * (B (p.2.1, G p.2) - p.2.2), by fun_prop⟩, fun u t => ?_,
    fun u t x hx => ?_, fun t x => by simp, fun u t x hx => ?_⟩
  · let C : ℝ → ℝ := fun x => A (t, x) + u * (B (t, x) - A (t, x))
    have hC : StrictMono C := fun x y h => by
      have a := hA t h
      have b := hB t h
      simp only at a b
      simp only [C]
      rcases u.2.1.lt_or_eq with hu | hu
      · nlinarith [mul_pos hu (sub_pos.2 b), mul_nonneg (sub_nonneg.2 u.2.2) (sub_pos.2 a).le]
      · rw [← hu]; linarith
    have hC1 : Surjective C := hsurj (by fun_prop) fun x hx => by
      simp only [C]; rw [hA1 t x hx, hB1 t x hx]; ring
    have hGt : Bijective fun x => G (t, x) :=
      ⟨fun x y h => by rw [← hG' t x, ← hG' t y]; exact congrArg (fun v => A (t, v)) h,
        fun x => ⟨A (t, x), hG t x⟩⟩
    have e : (C ∘ fun x => G (t, x)) = fun x => x + u * (B (t, G (t, x)) - x) := funext fun x => by
      simp [C, hG']
    exact e ▸ Bijective.comp ⟨hC.injective, hC1⟩ hGt
  · have e : G (t, x) = x := by rw [← hA1 t x hx, hG, hA1 t x hx]
    simp [e, hB1 t x hx]
  · simp [← hAα t x hx, ← hBβ t x hx, hG]

end FurtherTheory.HandleSlide

end
