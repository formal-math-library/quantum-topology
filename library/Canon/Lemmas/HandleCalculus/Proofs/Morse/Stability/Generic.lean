/-
Generic adapted pseudo-gradients.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Nearby

/-!
# Generic adapted pseudo-gradients

A pseudo-gradient of a Morse function is changed, off a closed set without critical points, to
one which is adapted at every critical point and none of whose orbits goes from a zero to another
of equal or smaller index: general position only changes a field away from the critical points.

## Main results

* `HandleCalculus.exists_isPseudoGradient_generic_adapted`.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- **Adapted general position.**  A pseudo-gradient is changed, off a closed set without
critical points, to one adapted at the critical points, with linear zeros and no orbit from a zero
to another one of equal or smaller index. -/
theorem exists_isPseudoGradient_generic_adapted (hf : IsMorseFunction (𝓡 n) f)
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient f X) {L : Set M} (hLc : IsClosed L)
    (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → IsAdaptedAt f X' p) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨X₁, hX₁, hXL, had⟩ := exists_isPseudoGradient_adapted hf hX hLc hL
  obtain ⟨X', hX', hX'L, hev, hzero, hno⟩ := exists_isPseudoGradient_generic_of_isLinearZero hf hX₁
    (fun p hp => let ⟨i, _, _, hi⟩ := (had p hp).isLinearZero; ⟨i, hi⟩) hLc hL
  exact ⟨X', hX', hX'L.trans hXL, fun p hp => (had p hp).congr (hev p hp), hzero, hno⟩

end HandleCalculus
