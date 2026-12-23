/-
The smooth profiles of two parallel strands through the ball.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles

* `FurtherTheory.IsAbsProfile f`: the function `f` is a smooth positive even version of the
  absolute value, equal to it from `1/2` on.
* `FurtherTheory.exists_isAbsProfile`: there is one.
* `FurtherTheory.exists_halfInterval`: an increasing reparametrisation which is `t / 2` on the
  middle half and has values strictly between `-1/2` and `1/2` on `[-1, 1]`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherTheory

/-- A smooth positive function which grows with the absolute value and equals it from `1/2`
on. -/
structure IsAbsProfile (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  pos : ∀ S, 0 < f S
  mono : ∀ S S', S ^ 2 ≤ S' ^ 2 → f S ≤ f S'
  mul_deriv_nonneg : ∀ S, 0 ≤ S * deriv f S
  eq_abs : ∀ S, 1 / 2 ≤ |S| → f S = |S|

/-- There is a smooth profile of the absolute value. -/
theorem exists_isAbsProfile : ∃ f, IsAbsProfile f := by
  obtain ⟨φ, hφ, hd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 25) (b := 1 / 4) (by norm_num) (f₀ := fun t : ℝ => t + 1 / 100) (f₁ := Real.sqrt)
    isOpen_univ isOpen_Ioi (subset_univ _)
    (fun t ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 25) ht)
    (contDiff_id.add contDiff_const).contDiffOn
    (fun t ht => ((Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt))
    (fun t _ => by simp)
    (fun t ht => by
      rw [(Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv]
      exact div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.2 ht)))
    (fun t ht => Real.le_sqrt_of_sq_le (by nlinarith [ht.1, ht.2]))
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  refine ⟨fun S => φ (S ^ 2), hφ.comp (contDiff_id.pow 2), fun S => ?_,
    fun S S' h => hm.monotone h, fun S => ?_, fun S hS => ?_⟩
  · refine lt_of_lt_of_le ?_ (hm.monotone (sq_nonneg S))
    rw [hl 0 (by norm_num)]
    norm_num
  · have h : HasDerivAt (fun S => φ (S ^ 2)) (deriv φ (S ^ 2) * (2 * S)) S := by
      have h2 : HasDerivAt (fun S : ℝ => S ^ 2) (2 * S) S := by simpa using hasDerivAt_pow 2 S
      exact (MonotoneInterpolation.hasDerivAt_of_contDiff hφ _).comp S h2
    rw [h.deriv]
    nlinarith [(hd (S ^ 2)).le, mul_nonneg (hd (S ^ 2)).le (sq_nonneg S)]
  · show φ (S ^ 2) = |S|
    rw [hr _ (by nlinarith [sq_abs S]), Real.sqrt_sq_eq_abs]

/-- A reparametrisation of `[-1, 1]` into the open middle half which is linear on the middle
half. -/
theorem exists_halfInterval :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, |φ t| < 1 / 2) ∧ ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), φ t = t / 2 := by
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (f₀ := fun t : ℝ => t / 2)
    (f₁ := fun t : ℝ => t / 16 + 3 / 8) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (contDiff_id.div_const _).contDiffOn ((contDiff_id.div_const _).add contDiff_const).contDiffOn
    (fun t _ => by simp) (fun t _ => by simp) fun t ht => by linarith [ht.2]
  obtain ⟨φ, hφ, hd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(3 / 4)) (b := -(1 / 2)) (by norm_num) (f₀ := fun t : ℝ => t / 16 - 3 / 8)
    (f₁ := φ₁) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    ((contDiff_id.div_const _).sub contDiff_const).contDiffOn hφ₁.contDiffOn
    (fun t _ => by simp) (fun t _ => hd₁ t)
    fun t ht => by rw [hl₁ t (by linarith [ht.2])]; linarith [ht.1]
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  refine ⟨φ, hφ, hd, fun t ht => abs_lt.2 ⟨?_, ?_⟩, fun t ht => ?_⟩
  · refine lt_of_lt_of_le ?_ (hm.monotone ht.1)
    rw [hl _ (by norm_num)]
    norm_num
  · refine lt_of_le_of_lt (hm.monotone ht.2) ?_
    rw [hr _ (by norm_num), hr₁ _ (by norm_num)]
    norm_num
  · rw [hr t (by linarith [ht.1]), hl₁ t ht.2]

end FurtherTheory
