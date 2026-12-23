/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Shear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Squeeze
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Straighten

/-!
# Pressing the box of a coupon

The box of a coupon is sheared, such that the places of arcs on its bases become narrower, and
pressed flat, by maps of space that move only points near the box.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.press`: the map that shears a box and presses it flat.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.injective_press`, `press_of_notMem`: it is injective and the
  identity off a neighbourhood of the box.
* `FurtherTheorems.GraphHQFT.Thickening.press_apply`: its values between the vertical sides of the box.
-/

open Set Function

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The function of the height that is `1` near the unit interval. -/
def fade (σ t : ℝ) : ℝ :=
  ramp (1 + σ / 2) (1 + σ) |2 * t - 1|

/-- The map that shears the box of a coupon and presses it flat. -/
def press (σ η : ℝ) (h₀ h₁ : ℝ → ℝ) (u w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := (shear η h₀ h₁ (u * (fade σ p.2.1 * ramp 1 (1 + σ) |p.2.2|)) (p.1, clip p.2.1)).1
  (x, p.2.1, squeeze 1 (1 + σ) (w * (ramp 1 (1 + σ) |2 * x - 1| * fade σ p.2.1)) p.2.2)

variable {σ η : ℝ} {h₀ h₁ : ℝ → ℝ} {u w : ℝ} {p : ℝ × ℝ × ℝ}

/-- The values of `fade` are between `0` and `1`. -/
theorem fade_mem (σ t : ℝ) : fade σ t ∈ Icc (0 : ℝ) 1 :=
  ramp_mem _ _ _

/-- Products of numbers between `0` and `1` are between `0` and `1`. -/
theorem mul_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩

/-- At the time `0` a shear is the identity. -/
theorem shear_zero (x : ℝ × ℝ) : shear η h₀ h₁ 0 x = x := by
  simp [shear]

/-- At the time `0` pressing is the identity. -/
theorem press_zero : press σ η h₀ h₁ 0 0 p = p := by
  simp [press, shear_zero, squeeze_zero]

/-- Pressing depends continuously on the time. -/
theorem continuous_press (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) :
    Continuous fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => press σ η h₀ h₁ q.1.1 q.1.2 q.2 := by
  have hr := continuous_ramp 1 (1 + σ)
  have hf : Continuous (fade σ) := by
    have := continuous_ramp (1 + σ / 2) (1 + σ)
    unfold fade
    fun_prop
  have hc := continuous_clip
  have hx : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (shear η h₀ h₁ (q.1.1 * (fade σ q.2.2.1 * ramp 1 (1 + σ) |q.2.2.2|))
        (q.2.1, clip q.2.2.1)).1 :=
    continuous_fst.comp ((continuous_shear η hc₀ hc₁).comp
      (f := fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => (q.1.1 * (fade σ q.2.2.1 * ramp 1 (1 + σ) |q.2.2.2|),
        (q.2.1, clip q.2.2.1))) (by fun_prop))
  exact hx.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
    ((continuous_squeeze (E := ℝ) 1 (1 + σ)).comp (Continuous.prodMk (by fun_prop) (by fun_prop))))

/-- **Pressing is injective.** -/
theorem injective_press (hσ : 0 < σ) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hm₀ : StrictMono h₀)
    (hm₁ : StrictMono h₁) (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1) :
    Injective (press σ η h₀ h₁ u w) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  obtain ⟨h₁', h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl : t = t', h₃⟩ := Prod.ext_iff.1 h₂
  simp only [press] at h₁' h₃
  rw [← h₁'] at h₃
  have hz : z = z' := by
    refine injective_squeeze (by linarith) ?_ h₃
    have := mul_mem_Icc (ramp_mem 1 (1 + σ) |2 * (shear η h₀ h₁
      (u * (fade σ t * ramp 1 (1 + σ) |z|)) (s, clip t)).1 - 1|) (fade_mem σ t)
    exact ⟨mul_nonneg hw.1 this.1, (mul_le_of_le_one_right hw.1 this.2).trans_lt hw.2⟩
  subst hz
  have hs : s = s' := (strictMono_shear hη.1 hη.2 hm₀ hm₁
    (mul_mem_Icc hu (mul_mem_Icc (fade_mem σ t) (ramp_mem 1 (1 + σ) |z|))) (clip t)).injective h₁'
  rw [hs]

/-- The map is the identity off a neighbourhood of the box. -/
theorem press_of_notMem (hσ : 0 < σ) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s)
    (hp : ¬ (|2 * p.1 - 1| < 1 + σ ∧ |2 * p.2.1 - 1| < 1 + σ ∧ |p.2.2| < 1 + σ)) :
    press σ η h₀ h₁ u w p = p := by
  rw [not_and_or, not_and_or, not_lt, not_lt, not_lt] at hp
  rcases hp with hp | hp | hp
  · have hs : p.1 ∉ Ioo (0 : ℝ) 1 := fun hs => by
      have : |2 * p.1 - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith
    simp only [press]
    rw [shear_of_fixed (hi₀ _ hs) (hi₁ _ hs), ramp_of_ge (by linarith) hp, zero_mul, mul_zero,
      squeeze_zero]
  · have hf : fade σ p.2.1 = 0 := ramp_of_ge (by linarith) hp
    simp [press, hf, shear_zero, squeeze_zero]
  · simp only [press]
    rw [ramp_of_ge (r := |p.2.2|) (by linarith) hp, mul_zero, mul_zero, shear_zero,
      squeeze_of_ge (by linarith) hp]

/-- Shears preserve the strip over the unit interval. -/
theorem shear_mem (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hm₀ : StrictMono h₀) (hm₁ : StrictMono h₁)
    (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s) (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s)
    (hu : u ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) :
    (shear η h₀ h₁ u x).1 ∈ Icc (0 : ℝ) 1 := by
  have hm := (strictMono_shear hη.1 hη.2 hm₀ hm₁ hu x.2).monotone
  have hfix : ∀ s ∉ Ioo (0 : ℝ) 1, (shear η h₀ h₁ u (s, x.2)).1 = s := fun s hs => by
    rw [shear_of_fixed (hi₀ s hs) (hi₁ s hs)]
  exact ⟨(hfix 0 (by simp)).ge.trans (hm hx.1), (hm hx.2).trans (hfix 1 (by simp)).le⟩

/-- The values between the vertical sides of the box. -/
theorem press_apply (hσ : 0 < σ) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hm₀ : StrictMono h₀)
    (hm₁ : StrictMono h₁) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) (hu : u ∈ Icc (0 : ℝ) 1) (hs : p.1 ∈ Icc (0 : ℝ) 1)
    (hz : p.2.2 ∈ Icc (-1 : ℝ) 1) : press σ η h₀ h₁ u w p =
      ((shear η h₀ h₁ (u * fade σ p.2.1) (p.1, clip p.2.1)).1, p.2.1,
        (1 - w * fade σ p.2.1) * p.2.2) := by
  have hz' : |p.2.2| ≤ 1 := abs_le.2 hz
  have hx := shear_mem hη hm₀ hm₁ hi₀ hi₁ (mul_mem_Icc hu (fade_mem σ p.2.1))
    (x := (p.1, clip p.2.1)) hs
  simp only [press]
  rw [ramp_of_le (r := |p.2.2|) (by linarith) hz', mul_one, ramp_of_le (by linarith)
    (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), one_mul, squeeze_of_le (by linarith) hz',
    smul_eq_mul]

end FurtherTheorems.GraphHQFT.Thickening

end
