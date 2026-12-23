/-
The number of times that a closed curve of the plane runs around the origin.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.ReversedLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Winding numbers of closed curves

A closed curve of the plane without the origin runs `w` times around the origin if it has a
continuous logarithm that increases by `2 π w i` in each period.

* `FurtherNotions.LoopClass.HasWinding c T w`: the closed curve `c` of period `T` runs `w` times around
  the origin.
* `FurtherNotions.LoopClass.HasWinding.of_div_mem_slitPlane`: the number is the same for close curves.
* `FurtherNotions.LoopClass.hasWinding_wrap`, `FurtherNotions.LoopClass.hasWinding_reversal`: the number for
  the part of a curve between two passages through a point, and for a curve with a part reversed.
-/

open Set Topology Complex
open scoped Real

namespace FurtherNotions.LoopClass

/-- The closed curve `c` of period `T` in the plane without the origin runs `w` times around the
origin. -/
def HasWinding (c : ℝ → ℂ) (T : ℝ) (w : ℤ) : Prop :=
  ∃ F : ℝ → ℂ, Continuous F ∧ (∀ u, exp (F u) = c u) ∧ ∀ u, F (u + T) = F u + w * (2 * π * I)

variable {c c' : ℝ → ℂ} {T : ℝ} {w : ℤ}

/-- Two closed curves with quotients off the negative real axis run the same number of times
around the origin. -/
theorem HasWinding.of_div_mem_slitPlane (h : HasWinding c T w) (hc' : Continuous c')
    (hp' : Function.Periodic c' T) (hcc' : ∀ u, c' u / c u ∈ slitPlane) : HasWinding c' T w := by
  obtain ⟨F, hF, hFc, hFT⟩ := h
  have hc0 : ∀ u, c u ≠ 0 := fun u => hFc u ▸ exp_ne_zero _
  have hc : Continuous c := (funext hFc : (fun u => exp (F u)) = c) ▸ hF.cexp
  have hp : ∀ u, c (u + T) = c u := fun u => by
    rw [← hFc, hFT, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hFc]
  refine ⟨fun u => F u + log (c' u / c u), hF.add (Continuous.clog (hc'.div hc hc0) hcc'),
    fun u => ?_, fun u => ?_⟩
  · have h0 := slitPlane_ne_zero (hcc' u)
    rw [exp_add, hFc, exp_log h0, mul_div_cancel₀ _ (hc0 u)]
  · dsimp only
    rw [hFT, hp', hp]
    ring

/-- A path with equal ends that has a continuous logarithm runs as often around the origin as the
logarithm tells. -/
theorem hasWinding_wrap {F : ℝ → ℂ} (hF : Continuous F) {a L : ℝ} (hL : 0 < L)
    (hFa : F (a + L) = F a + w * (2 * π * I)) :
    HasWinding (fun u => exp (F (toIcoMod hL a u))) L w := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set G : ℝ → ℂ := fun v => F v - (v - a) / L * (w * (2 * π * I)) with hG
  have hGc : Continuous fun u => G (toIcoMod hL a u) := continuous_wrap hL
    (Continuous.continuousOn (by fun_prop)) (by
      simp only [hG, hFa]
      push_cast
      field_simp
      ring)
  refine ⟨fun u => G (toIcoMod hL a u) + (u - a) / L * (w * (2 * π * I)),
    hGc.add (by fun_prop), fun u => ?_, fun u => ?_⟩
  · have h1 := toIcoMod_add_toIcoDiv_zsmul hL a u
    rw [zsmul_eq_mul] at h1
    have h2 : G (toIcoMod hL a u) + (u - a) / L * (w * (2 * π * I)) =
        F (toIcoMod hL a u) + (toIcoDiv hL a u * w : ℤ) * (2 * π * I) := by
      simp only [hG]
      have h3 : (u : ℂ) = toIcoMod hL a u + toIcoDiv hL a u * L := by exact_mod_cast h1.symm
      rw [h3]
      push_cast
      field_simp
      ring
    dsimp only
    rw [h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · dsimp only
    rw [toIcoMod_add_right]
    push_cast
    field_simp
    ring

/-- If the part of a closed curve between two passages through a point is reversed, it runs around
the origin in the opposite direction. -/
theorem hasWinding_reversal {F : ℝ → ℂ} (hF : Continuous F) {s t a : ℝ} {m : ℤ} (hT : 0 < T)
    (hFT : ∀ u, F (u + T) = F u + w * (2 * π * I)) (hst : F t = F s + m * (2 * π * I))
    (has : a < s) (hlt : s < t) (hat : t < a + T) :
    HasWinding (fun u => reversal (fun v => exp (F v)) s t (toIcoMod hT a u)) T (w - 2 * m) := by
  set G : ℝ → ℂ := fun v => if v ≤ s then F v else if v ≤ t then F (s + t - v) - m * (2 * π * I)
    else F v - 2 * (m * (2 * π * I)) with hG
  have hGc : Continuous G := by
    refine hF.if_le ((Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      ?_)) continuous_id continuous_const ?_
    · rintro v rfl
      rw [add_sub_cancel_right, hst]
      ring
    · rintro v rfl
      rw [if_pos hlt.le, add_sub_cancel_left, hst]
      ring
  have hexp : ∀ k : ℤ, exp (k * (2 * π * I)) = 1 := fun k => exp_int_mul_two_pi_mul_I k
  have hGr : ∀ v, exp (G v) = reversal (fun v => exp (F v)) s t v := by
    intro v
    simp only [hG, reversal]
    by_cases h1 : v ≤ s
    · rw [if_pos h1]
      rcases h1.eq_or_lt with rfl | h2
      · rw [if_pos ⟨le_rfl, hlt.le⟩, add_sub_cancel_left, hst, exp_add, hexp, mul_one]
      · rw [if_neg fun h3 => not_le.2 h2 h3.1]
    · rw [if_neg h1]
      by_cases h2 : v ≤ t
      · rw [if_pos h2, if_pos ⟨(not_le.1 h1).le, h2⟩, exp_sub, hexp, div_one]
      · rw [if_neg h2, if_neg fun h3 => h2 h3.2, ← mul_assoc,
          show (2 : ℂ) * m = ((2 * m : ℤ) : ℂ) by push_cast; ring, exp_sub, hexp, div_one]
  have h1 := hasWinding_wrap (w := w - 2 * m) hGc hT (a := a) (by
    simp only [hG]
    rw [if_neg (not_le.2 (hlt.trans hat)), if_neg (not_le.2 hat), if_pos has.le, hFT]
    push_cast
    ring)
  simpa only [hGr] using h1

end FurtherNotions.LoopClass
