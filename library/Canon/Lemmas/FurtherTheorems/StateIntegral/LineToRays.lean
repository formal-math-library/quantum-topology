/-
An integral over a line as an integral over two rays.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Contour
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# From a line to two rays

A horizontal line is deformed into two rays which start at one point below it.

## Main results

* `FurtherTheorems.StateIntegral.integral_line_eq`: the integral over the line.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- Translation of a half-line. -/
theorem integral_Ioi_add {h : ℝ → ℂ} (R : ℝ) :
    ∫ t in Ioi (0 : ℝ), h (R + t) = ∫ t in Ioi R, h t := by
  have := (measurePreserving_add_left volume R).setIntegral_preimage_emb
    (measurableEmbedding_addLeft R) h (Ioi R)
  rwa [preimage_const_add_Ioi, sub_self] at this

theorem integrableOn_Ioi_add {h : ℝ → ℂ} {R : ℝ} :
    IntegrableOn (fun t => h (R + t)) (Ioi 0) ↔ IntegrableOn h (Ioi R) := by
  have := (measurePreserving_add_left volume R).integrableOn_comp_preimage
    (measurableEmbedding_addLeft R) (f := h) (s := Ioi R)
  rwa [preimage_const_add_Ioi, sub_self] at this

/-- Reflection of a half-line. -/
theorem integral_Iic_sub {h : ℝ → ℂ} (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), h (a - t) = ∫ t in Iic a, h t := by
  have h1 := integral_comp_neg_Iic a fun t => h (-t)
  simp only [neg_neg] at h1
  rw [h1, ← integral_Ioi_add (h := fun t => h (-t)) (-a)]
  simp only [neg_add, neg_neg, sub_eq_add_neg]

theorem integrableOn_Iic_sub {h : ℝ → ℂ} {a : ℝ}
    (hi : IntegrableOn (fun t => h (a - t)) (Ioi 0)) : IntegrableOn h (Iic a) := by
  have := (volume.measurePreserving_sub_left a).integrableOn_comp_preimage
    (measurableEmbedding_subLeft a) (f := h) (s := Iio a)
  rw [preimage_const_sub_Iio, sub_self] at this
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  exact this.1 hi

variable {f : ℂ → ℂ} {s s₀ s₁ s₂ : Set ℂ}

/-- On a ray along which it decays exponentially a function is integrable. -/
theorem integrableOn_ray (hf : DifferentiableOn ℂ f s) {p u : ℂ} {C δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ r : ℝ, 0 ≤ r → p + r * u ∈ s)
    (hC : ∀ r : ℝ, 0 ≤ r → ‖f (p + r * u)‖ ≤ C * Real.exp (-δ * r)) :
    IntegrableOn (fun r : ℝ => f (p + r * u)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hδ).const_mul C)
    ((hf.continuousOn.comp (by fun_prop) fun r hr => hmem r (mem_Ioi.1 hr).le).aestronglyMeasurable
      measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun r hr => hC r (mem_Ioi.1 hr).le)

/-- **A line deformed into two rays.**  The rays start at `p` in the directions `u` and `v` and meet
the line at the height `y` after `R` and `R'`. -/
theorem integral_line_eq {p u v : ℂ} {y R R' C C' δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h₀ : Convex ℝ s₀) (d₀ : DifferentiableOn ℂ f s₀) (h₁ : Convex ℝ s₁)
    (d₁ : DifferentiableOn ℂ f s₁) (h₂ : Convex ℝ s₂) (d₂ : DifferentiableOn ℂ f s₂)
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (e₁ : (p + R * u).im = y) (e₂ : (p + R' * v).im = y)
    (hle : (p + R * u).re ≤ (p + R' * v).re) (m₀ : p ∈ s₀) (m₁ : p + R * u ∈ s₀)
    (m₂ : p + R' * v ∈ s₀)
    (w₁ : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → p + R * u + r * (-1) + r' * u ∈ s₁)
    (b₁ : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      ‖f (p + R * u + r * (-1) + r' * u)‖ ≤ C * Real.exp (-δ * (r + r')))
    (w₂ : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → p + R' * v + r * 1 + r' * v ∈ s₂)
    (b₂ : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      ‖f (p + R' * v + r * 1 + r' * v)‖ ≤ C' * Real.exp (-δ' * (r + r'))) :
    ∫ t : ℝ, f (t + y * I) =
      (∫ t in Ioi (0 : ℝ), f (p + t * v) * v) - ∫ t in Ioi (0 : ℝ), f (p + t * u) * u := by
  obtain ⟨F, hF⟩ := exists_integral_segment h₀ d₀
  have i₁ := integral_ray_eq h₁ d₁ hδ w₁ b₁
  have i₂ := integral_ray_eq h₂ d₂ hδ' w₂ b₂
  set p₁ := p + R * u with hp₁
  set p₂ := p + R' * v with hp₂
  have q₁ : (p₁.re : ℂ) + y * I = p₁ := by rw [← e₁, re_add_im]
  have q₂ : (p₂.re : ℂ) + y * I = p₂ := by rw [← e₂, re_add_im]
  -- integrability on the four half-lines
  have n₁ := integrableOn_ray (p := p₁) (u := -1) (C := C) d₁ hδ
    (fun r hr => by simpa using w₁ r 0 hr le_rfl) fun r hr => by simpa using b₁ r 0 hr le_rfl
  have n₂ := integrableOn_ray (p := p₂) (u := 1) (C := C') d₂ hδ'
    (fun r hr => by simpa using w₂ r 0 hr le_rfl) fun r hr => by simpa using b₂ r 0 hr le_rfl
  have n₃ := integrableOn_ray (p := p₁) (u := u) (C := C) d₁ hδ
    (fun r hr => by simpa using w₁ 0 r le_rfl hr) fun r hr => by simpa using b₁ 0 r le_rfl hr
  have n₄ := integrableOn_ray (p := p₂) (u := v) (C := C') d₂ hδ'
    (fun r hr => by simpa using w₂ 0 r le_rfl hr) fun r hr => by simpa using b₂ 0 r le_rfl hr
  -- the rays from `p`
  have ray {w q : ℂ} {S : ℝ} (hS : 0 ≤ S) (hq : q = p + S * w) (hm : q ∈ s₀)
      (hn : IntegrableOn (fun r : ℝ => f (q + r * w)) (Ioi 0)) :
      ∫ t in Ioi (0 : ℝ), f (p + t * w) * w =
        F q - F p + ∫ t in Ioi (0 : ℝ), f (q + t * w) * w := by
    have e (t : ℝ) : q + t * w = p + ((S + t : ℝ) : ℂ) * w := by
      rw [hq]
      push_cast
      ring
    simp only [e] at hn ⊢
    have h1 := integrableOn_Ioi_add (h := fun t : ℝ => f (p + t * w) * w) (R := S) |>.1
      (hn.mul_const w)
    rw [integral_Ioi_add (h := fun t : ℝ => f (p + t * w) * w),
      ← intervalIntegral.integral_interval_add_Ioi' (b := S) _ h1, hF p w S hS m₀ (hq ▸ hm), hq]
    exact ((d₀.continuousOn.comp (by fun_prop) fun t ht =>
      segment_mem h₀ m₀ (hq ▸ hm) ht.1 ht.2).mul_const w).intervalIntegrable_of_Icc hS
  rw [ray hR hp₁ m₁ n₃, ray hR' hp₂ m₂ n₄, ← i₁, ← i₂]
  -- the line
  set g : ℝ → ℂ := fun t => f (t + y * I) with hg
  have eg₁ (t : ℝ) : g (p₁.re + t) = f (p₁ + t * 1) := congrArg f (by
    push_cast
    linear_combination q₁)
  have eg₁' (t : ℝ) : g (p₁.re - t) = f (p₁ + t * -1) := congrArg f (by
    push_cast
    linear_combination q₁)
  have eg₂ (t : ℝ) : g (p₂.re + t) = f (p₂ + t * 1) := congrArg f (by
    push_cast
    linear_combination q₂)
  have g₁ : IntegrableOn g (Iic p₁.re) := integrableOn_Iic_sub (by simpa only [eg₁'] using n₁)
  have g₂ : IntegrableOn g (Ioi p₂.re) := integrableOn_Ioi_add.1 (by simpa only [eg₂] using n₂)
  have q₃ : p₁ + (p₂.re - p₁.re : ℝ) * 1 = p₂ := by
    push_cast
    linear_combination q₂ - q₁
  have hS : 0 ≤ p₂.re - p₁.re := sub_nonneg.2 hle
  have hm := hF p₁ 1 _ hS m₁ (by rwa [q₃])
  rw [q₃] at hm
  have hc : ContinuousOn (fun t : ℝ => g (p₁.re + t)) (Icc 0 (p₂.re - p₁.re)) := by
    simp only [eg₁]
    exact d₀.continuousOn.comp (by fun_prop) fun t ht =>
      segment_mem h₀ m₁ (by rwa [q₃]) ht.1 ht.2
  have g₃ : IntervalIntegrable g volume p₁.re p₂.re := by
    refine (IntervalIntegrable.comp_add_left_iff (c := p₁.re)).1 ?_
    rw [sub_self]
    exact hc.intervalIntegrable_of_Icc hS
  have g₄ : ∫ t in p₁.re..p₂.re, g t = F p₂ - F p₁ := by
    rw [← hm]
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := p₂.re - p₁.re) g p₁.re
    rw [add_zero, add_sub_cancel] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => by simp only [eg₁, mul_one]
  have g₅ : IntegrableOn g (Ioi p₁.re) := by
    rw [← Ioc_union_Ioi_eq_Ioi hle]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 g₃).union g₂
  rw [← intervalIntegral.integral_Iic_add_Ioi g₁ g₅,
    ← intervalIntegral.integral_interval_add_Ioi g₅ g₂, g₄, ← integral_Iic_sub,
    ← integral_Ioi_add (h := g) p₂.re]
  simp only [eg₁', eg₂, mul_one, mul_neg, integral_neg]
  ring

end FurtherTheorems.StateIntegral

end
