/-
A closed curve which is a graph over a direction on a window of parameters and injective outside
the window is injective up to its period.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Injectivity of a closed curve from a window of parameters

A closed curve in space is given by a function of period `2 * π`.  Such a curve is injective up
to its period as soon as three parts of this property hold separately: on a window of parameters
the curve is a graph over a direction of the plane, off the window it is injective up to the
period, and no point of the window is a point of the rest of the curve.  This is how the
injectivity of a knot that was changed inside a window is checked.

## Main results

* `Kontsevich.Invariance.exists_int_of_window`: a closed curve that is a graph on a window, is
  injective up to the period off the window, and whose window does not meet the rest, is
  injective up to the period.
-/

open Set

namespace Kontsevich

namespace Invariance

/-- A closed curve is injective up to the period if it is a graph over a direction of the plane
on a window of parameters, injective up to the period outside the window, and its points of the
window are not points of the rest.  The window is a proper interval shorter than a period, as in
the applications; the argument does not use these two hypotheses. -/
theorem exists_int_of_window {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic c (2 * Real.pi)) {A B : ℝ} (_hAB : A < B)
    (_hB : B < A + 2 * Real.pi) {ν₀ ν₁ : ℝ}
    (hgraph : StrictMonoOn (fun s => c s 0 * ν₀ + c s 1 * ν₁) (Icc A B))
    (hout : ∀ s t, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Ioo A B) →
      (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo A B) → c s = c t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hsep : ∀ s ∈ Icc A B, ∀ t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc A B) → c s ≠ c t) :
    ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro s t hst
  -- the curve takes the same value at all the translates of a parameter
  have htr : ∀ (x : ℝ) (k : ℤ), c (x + k * (2 * Real.pi)) = c x := fun x k => hper.int_mul k x
  by_cases hs : ∃ i : ℤ, s + i * (2 * Real.pi) ∈ Icc A B
  · obtain ⟨i, hi⟩ := hs
    by_cases ht : ∃ j : ℤ, t + j * (2 * Real.pi) ∈ Icc A B
    · -- both parameters have a translate in the window, where the curve is a graph
      obtain ⟨j, hj⟩ := ht
      have hc : c (s + i * (2 * Real.pi)) = c (t + j * (2 * Real.pi)) := by
        rw [htr, htr, hst]
      have heq : s + i * (2 * Real.pi) = t + j * (2 * Real.pi) :=
        hgraph.injOn hi hj (by simp only [hc])
      exact ⟨j - i, by push_cast; linarith⟩
    · -- a point of the window is not a point of the rest
      exact absurd ((htr s i).trans hst) (hsep _ hi t fun k hk => ht ⟨k, hk⟩)
  · by_cases ht : ∃ j : ℤ, t + j * (2 * Real.pi) ∈ Icc A B
    · obtain ⟨j, hj⟩ := ht
      exact absurd ((htr t j).trans hst.symm) (hsep _ hj s fun k hk => hs ⟨k, hk⟩)
    · -- neither parameter has a translate in the window
      exact hout s t (fun k hk => hs ⟨k, Ioo_subset_Icc_self hk⟩)
        (fun k hk => ht ⟨k, Ioo_subset_Icc_self hk⟩) hst

end Invariance

end Kontsevich
