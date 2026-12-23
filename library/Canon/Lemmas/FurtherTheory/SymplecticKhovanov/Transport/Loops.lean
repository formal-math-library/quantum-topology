/-
Transport along loops of configurations.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Regularity
import Canon.SymplecticKhovanov.Braid

/-!
# Transport along loops of configurations

A centred loop of configurations is a loop in the base of the tame family of the fibres of the
slice, so that the compact subsets of the fibre have rescaled transports along it.

## Main result

* `SeidelSmith.exists_transport`
-/

open EmbeddedKahler Function FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {μ : Fin (2 * n) → ℂ} {γ : ℝ → Fin (2 * n) → ℂ}

/-- The fibres along a loop of configurations are members of the family. -/
theorem fibre_comp_eq_level (hn : 1 ≤ n) (γ : ℝ → Fin (2 * n) → ℂ) :
    (fun s => fibre n (γ s)) = fun s => Transport.level (fibreEquation n) (γ s) :=
  funext fun s => (Transport.level_fibreEquation hn (γ s)).symm

/-- **Compact subsets of the fibre have rescaled transports** along loops of configurations, by maps
that are smooth with smooth inverses and change the Liouville form by differentials up to a
factor. -/
theorem exists_transport (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ) {L : Set (Slice n)}
    (hc : IsCompact L) (hL : L ⊆ fibre n μ) :
    ∃ (c τ : ℝ) (U : Slice n → ℝ → Slice n) (g : ℝ → Slice n → Slice n),
      IsRescaledTransport (fun s => fibre n (γ s)) c τ U ∧ (∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) ∧
      (∀ s ∈ Icc 0 (1 + τ), ContDiff ℝ ∞ (fun y => U y s) ∧ ContDiff ℝ ∞ (g s) ∧
        (∀ y ∈ L, g s (U y s) = y) ∧ ∃ (r : ℝ) (k : Slice n → ℝ), ContDiff ℝ ∞ k ∧
          ∀ y ∈ L, ∀ v ∈ tangent (fibre n μ) y, liouvilleForm (U y s)
            (fderiv ℝ (fun y => U y s) y v) = r * liouvilleForm y v + fderiv ℝ k y v) ∧
      ContinuousOn (fun p : ℝ × Slice n => U p.2 p.1) (Icc 0 (1 + τ) ×ˢ L) ∧
      ContinuousOn (fun p : ℝ × Slice n => fderiv ℝ (fun y => U y p.1) p.2)
        (Icc 0 (1 + τ) ×ˢ L) := by
  obtain ⟨hγs, rfl, -, hγi⟩ := hγ
  rw [← Transport.level_fibreEquation hn (γ 0)] at hL
  obtain ⟨c, τ, U, g, hU, hLc, hUs, hUc, hUd⟩ :=
    (Transport.isTameFamily_fibreEquation hn).exists_transport hγs (fun s hs => (hγi s hs).1) hc hL
  refine ⟨c, τ, U, g, ?_, hLc, fun s hs => ?_, hUc.continuousOn, hUd.continuousOn⟩
  · rwa [fibre_comp_eq_level hn]
  · obtain ⟨h1, h2, h3, h4⟩ := hUs s hs
    rw [Transport.level_fibreEquation hn] at h4
    exact ⟨h1, h2, fun y _ => h3 y, h4⟩

end SeidelSmith
