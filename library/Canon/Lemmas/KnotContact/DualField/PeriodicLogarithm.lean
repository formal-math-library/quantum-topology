/-
A doubly periodic logarithm of a map of the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.PathConnected

/-!
# A doubly periodic logarithm

The complex parts `a`, `b` of unit quaternions over the plane, `q = a + b j`, describe how one frame
lies in another one.  If a vector of the one frame is nowhere orthogonal to a vector of the other
one, the turns of `a` along the periods of the plane are those of an angle between the frames.

## Main result

* `KnotContact.exists_periodic_log`
-/

open Complex ComplexConjugate Set
open scoped Real

noncomputable section

namespace KnotContact

/-- The position of one frame in another one, as a complex number. -/
def frameOffset (a b : ℂ) : ℂ := ⟨2 * (a * conj b).im, (a ^ 2 + b ^ 2).im⟩

private theorem mem_slitPlane_of_im_pos {a b : ℂ} (h : 0 < (a * b).im) :
    2 * I * (conj a * b) * conj (frameOffset a b) ∈ slitPlane := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  have hab : 0 < a₁ * b₂ + a₂ * b₁ := h
  have e : 2 * I * (conj (⟨a₁, a₂⟩ : ℂ) * ⟨b₁, b₂⟩) * conj (frameOffset ⟨a₁, a₂⟩ ⟨b₁, b₂⟩) =
      ⟨(2 * (a₂ * b₁ - a₁ * b₂)) ^ 2 + 4 * ((a₁ * b₁ + a₂ * b₂) * (a₁ * a₂ + b₁ * b₂)),
        4 * ((a₂ * b₁ - a₁ * b₂) * (a₁ * b₁ + a₂ * b₂ - (a₁ * a₂ + b₁ * b₂)))⟩ := by
    apply Complex.ext <;> simp [frameOffset, pow_two] <;> ring
  rw [e, mem_slitPlane_iff, or_iff_not_imp_right, not_not]
  intro h1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left four_ne_zero) with h2 | h2
  · have h3 : a₂ * b₁ = a₁ * b₂ := sub_eq_zero.1 h2
    have h4 : 0 < a₁ * b₂ := by linarith
    have h5 : (a₁ * b₁ + a₂ * b₂) * (a₁ * a₂ + b₁ * b₂) =
        a₁ * b₂ * (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
      linear_combination (a₁ ^ 2 + b₂ ^ 2) * h3
    have h6 : 0 < a₁ ^ 2 := by
      have : a₁ ≠ 0 := fun h => by simp [h] at h4
      positivity
    show 0 < (2 * (a₂ * b₁ - a₁ * b₂)) ^ 2 + _
    rw [h5, h2]
    nlinarith [mul_pos h4 (show 0 < a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 by positivity)]
  · show 0 < (2 * (a₂ * b₁ - a₁ * b₂)) ^ 2 + _
    rw [← sub_eq_zero.1 h2]
    have h3 : (a₂ * b₁ - a₁ * b₂) ^ 2 + (a₁ * b₁ + a₂ * b₂) ^ 2 =
        (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by ring
    have h4 : 0 < (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
      have : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) =
        (a₁ * b₂ + a₂ * b₁) ^ 2 + (a₁ * b₁ - a₂ * b₂) ^ 2 := by ring
      rw [this]
      have := pow_pos hab 2
      nlinarith [sq_nonneg (a₁ * b₁ - a₂ * b₂)]
    nlinarith

/-- **A doubly periodic logarithm** of a map that turns half as much as an angle. -/
theorem exists_periodic_log {a b : ℝ × ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ t, 0 < (a t * b t).im) {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hper : ∀ s, Θ (s + 2 * π) = Θ s - 2 * π)
    (h : ∀ t, frameOffset (a t) (b t) = ‖frameOffset (a t) (b t)‖ * exp ((t.2 - Θ t.1 : ℝ) * I))
    (h₁ : ∀ t : ℝ × ℝ, a (t.1 + 2 * π, t.2) = -a t ∧ b (t.1 + 2 * π, t.2) = -b t)
    (h₂ : ∀ t : ℝ × ℝ, a (t.1, t.2 + 2 * π) = -a t ∧ b (t.1, t.2 + 2 * π) = -b t) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ (∀ t : ℝ × ℝ, L (t.1 + 2 * π, t.2) = L t) ∧
      (∀ t : ℝ × ℝ, L (t.1, t.2 + 2 * π) = L t) ∧
      ∀ t, exp (L t) = exp ((t.1 + t.2 : ℝ) / 2 * I) * a t := by
  have hc : Continuous fun t => frameOffset (a t) (b t) := by
    have e : ∀ t, frameOffset (a t) (b t) = ((2 * (a t * conj (b t)).im : ℝ) : ℂ) +
        ((a t ^ 2 + b t ^ 2).im : ℝ) * I := fun t => by
      apply Complex.ext <;> simp [frameOffset]
    simp only [e]
    have := Complex.continuous_conj
    fun_prop
  set A : ℝ × ℝ → ℂ := fun t =>
    ((normSq (a t) * ‖frameOffset (a t) (b t)‖ : ℝ) : ℂ) * (-(2 * I * (a t * b t))) with hA
  set X : ℝ × ℝ → ℂ := fun t =>
    2 * I * (conj (a t) * b t) * conj (frameOffset (a t) (b t)) with hX
  have hXs : ∀ t, X t ∈ slitPlane := fun t => mem_slitPlane_of_im_pos (hab t)
  have hAs : ∀ t, A t ∈ slitPlane := fun t => by
    have h1 : a t ≠ 0 := fun h => by simpa [h] using hab t
    have h2 : frameOffset (a t) (b t) ≠ 0 := fun h =>
      slitPlane_ne_zero (hXs t) (by simp only [hX, h, map_zero, mul_zero])
    refine Or.inl ?_
    have h3 : (A t).re = normSq (a t) * ‖frameOffset (a t) (b t)‖ * (2 * (a t * b t).im) := by
      rw [hA, re_ofReal_mul]
      simp
    rw [h3]
    have := normSq_pos.2 h1
    have := norm_pos_iff.2 h2
    have := hab t
    positivity
  set M : ℝ × ℝ → ℂ := fun t => log (A t) - log (X t) + (t.1 + Θ t.1 + π : ℝ) * I with hM
  have hMc : Continuous M := by
    have h1 : Continuous A := by
      have := Complex.continuous_normSq
      fun_prop
    have h2 : Continuous X := by
      have := Complex.continuous_conj
      fun_prop
    exact ((h1.clog hAs).sub (h2.clog hXs)).add (by fun_prop)
  have hsq : ∀ t, exp (M t / 2) ^ 2 = (exp ((t.1 + t.2 : ℝ) / 2 * I) * a t) ^ 2 := fun t => by
    have h1 : exp (M t / 2) ^ 2 = exp (M t) := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : exp ((t.1 + Θ t.1 + π : ℝ) * I) =
        -(exp ((t.1 + t.2 : ℝ) / 2 * I) ^ 2 * exp (-((t.2 - Θ t.1 : ℝ) * I))) := by
      rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, ← exp_nat_mul, ← exp_add, mul_neg_one]
      congr 2
      push_cast
      ring
    have h3 : a t ^ 2 * conj (a t) = normSq (a t) * a t := by
      rw [sq, mul_assoc, mul_conj, mul_comm]
    have h4 : conj (frameOffset (a t) (b t)) =
        ‖frameOffset (a t) (b t)‖ * exp (-((t.2 - Θ t.1 : ℝ) * I)) := by
      conv_lhs => rw [h t]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    rw [h1, hM, exp_add, exp_sub, exp_log (slitPlane_ne_zero (hAs t)),
      exp_log (slitPlane_ne_zero (hXs t)), div_mul_eq_mul_div,
      div_eq_iff (slitPlane_ne_zero (hXs t)), h2]
    simp only [hA, hX, h4]
    push_cast
    linear_combination (-2 * I * b t * ‖frameOffset (a t) (b t)‖ *
      exp ((t.1 + t.2 : ℂ) / 2 * I) ^ 2 * exp (-((t.2 - Θ t.1 : ℂ) * I))) * h3
  have hp₁ : ∀ t : ℝ × ℝ, M (t.1 + 2 * π, t.2) = M t := fun t => by
    have h1 : frameOffset (-a t) (-b t) = frameOffset (a t) (b t) := by simp [frameOffset]
    simp only [hM, hA, hX, (h₁ t).1, (h₁ t).2, h1, hper, normSq_neg, map_neg, neg_mul_neg]
    congr 3
    ring
  have hp₂ : ∀ t : ℝ × ℝ, M (t.1, t.2 + 2 * π) = M t := fun t => by
    have h1 : frameOffset (-a t) (-b t) = frameOffset (a t) (b t) := by simp [frameOffset]
    simp only [hM, hA, hX, (h₂ t).1, (h₂ t).2, h1, normSq_neg, map_neg, neg_mul_neg]
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := fun t : ℝ × ℝ => exp (M t / 2))
    (g := fun t : ℝ × ℝ => exp ((t.1 + t.2 : ℝ) / 2 * I) * a t) (by fun_prop) (by fun_prop)
    (fun t _ => hsq t) (fun {t} _ => mul_ne_zero (exp_ne_zero _) fun h => by
      simpa [h] using hab t) with h3 | h3
  · exact ⟨fun t => M t / 2, by fun_prop, fun t => by simp only [hp₁], fun t => by simp only [hp₂],
      fun t => h3 (mem_univ t)⟩
  · refine ⟨fun t => M t / 2 + π * I, by fun_prop, fun t => by simp only [hp₁],
      fun t => by simp only [hp₂], fun t => ?_⟩
    rw [exp_add, exp_pi_mul_I]
    have := h3 (mem_univ t)
    simp only [Pi.neg_apply] at this
    rw [this]
    ring

end KnotContact
