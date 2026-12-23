import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Points listed counterclockwise are in convex position

Four points of the plane that can be listed so that every three of them, in that order, span
positive area are convexly independent.

## Main results

* `FurtherTheory.convexIndependent_of_counterclockwise`.
-/

namespace FurtherTheory

/-- Four points listed counterclockwise are convexly independent. -/
theorem convexIndependent_of_counterclockwise (σ : Equiv.Perm (Fin 4)) {q : Fin 4 → ℂ}
    (h : ∀ i j k, σ i < σ j → σ j < σ k → 0 < ((q j).re - (q i).re) * ((q k).im - (q i).im) -
      ((q j).im - (q i).im) * ((q k).re - (q i).re)) :
    ConvexIndependent ℝ q := by
  suffices ∀ i, q i ∉ convexHull ℝ (q '' {i}ᶜ) by
    rw [convexIndependent_iff_notMem_convexHull_sdiff]
    exact fun i t hi => this i (convexHull_mono (Set.image_mono fun x hx => hx.2) hi)
  intro i hi
  let T : ℂ → ℂ → ℂ → ℝ := fun a b c =>
      (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)
  set f : Fin 4 → Fin 4 := fun r => σ.symm (σ i + r)
  have hcyc : ∀ r u w : Fin 4, r < u → u < w →
      0 < T (q (f r)) (q (f u)) (q (f w)) := by
    intro r u w hru huw
    have key : ∀ p r u w : Fin 4, r < u → u < w → (p + r < p + u ∧ p + u < p + w) ∨
        (p + u < p + w ∧ p + w < p + r) ∨ (p + w < p + r ∧ p + r < p + u) := by decide
    have hp : ∀ r, σ (f r) = σ i + r := fun r => σ.apply_symm_apply _
    rcases key (σ i) r u w hru huw with h' | h' | h' <;>
    · simp only [← hp] at h'
      have := h _ _ _ h'.1 h'.2
      simp only [T] at this ⊢
      linarith
  have hmem : q i ∈ {x : ℂ | 0 ≤ T (q (f 3)) (q (f 1)) x} := by
    refine convexHull_min ?_ ?_ hi
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨r, rfl⟩ : ∃ r, k = f r := ⟨σ k - σ i, by simp [f]⟩
      have hr : r ≠ 0 := fun hr => hk (by simp [f, hr])
      show 0 ≤ T (q (f 3)) (q (f 1)) (q (f r))
      rcases (show ∀ r : Fin 4, r ≠ 0 → r = 1 ∨ r = 2 ∨ r = 3 by decide) r hr with h' | h' | h' <;>
        subst h'
      · simp [T, mul_comm]
      · have := hcyc 1 2 3 (by decide) (by decide)
        simp only [T] at this ⊢
        linarith
      · simp [T]
    · intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have : T (q (f 3)) (q (f 1)) (s • x + t • y) =
          s * T (q (f 3)) (q (f 1)) x +
            t * T (q (f 3)) (q (f 1)) y := by
        obtain rfl : t = 1 - s := by linarith
        simp [T]; ring
      rw [this]; positivity
  have h0 : f 0 = i := by simp [f]
  have := hcyc 0 1 3 (by decide) (by decide)
  rw [h0] at this
  simp only [Set.mem_ofPred_eq, T] at hmem this
  linarith

end FurtherTheory
