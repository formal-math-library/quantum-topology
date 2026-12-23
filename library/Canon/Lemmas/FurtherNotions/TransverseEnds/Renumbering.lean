/-
Bands which respect the directions of the framed points, for the points in another order.
-/
import Canon.Lemmas.Skein.Relative.Directed

/-!
# Renumbered framed points

Bands which end at framed points end there too when the points are numbered in another way, and
they respect the same directions.

## Main results

* `Skein.Directed.IsRelLink.reindex`: the same bands for the framed points in another order.
* `Skein.IsDirectedRelLink.reindex`: the same for relative framed links which respect the
  directions, so for transverse bands.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k k' : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}

/-- The bands of a relative framed link, for the same framed points numbered in another way. -/
theorem IsRelLinkParam.reindex {ξ' : Fin k' → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (π : Fin k' ≃ Fin k)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ (π i) t) : IsRelLinkParam I N ξ' b a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun j => ?_, fun i => ?_⟩
  · obtain ⟨i, i', hi⟩ := h₈ j
    refine ⟨π.symm i, π.symm i', fun t ht => ?_⟩
    rw [hξ _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, hξ _ _ ht, π.apply_symm_apply,
      π.apply_symm_apply]
    exact hi t ht
  · rw [hξ i 0 ⟨by norm_num, by norm_num⟩]
    exact h₉ (π i)

/-- Directed bands end at the same framed points numbered in another way. -/
theorem Directed.IsRelLink.reindex {ξ' : Fin k' → ℝ → W} (h : Directed.IsRelLink I N ξ L)
    (π : Fin k' ≃ Fin k) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ (π i) t) :
    Directed.IsRelLink I N ξ' L := by
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  exact ⟨n, m, b, a, hp.reindex π hξ, hL⟩

/-- A relative framed link which respects the directions, for the same framed points numbered in
another way. -/
theorem IsDirectedRelLink.reindex {ξ' : Fin k' → ℝ → W} (h : IsDirectedRelLink I N ξ L)
    (π : Fin k' ≃ Fin k) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ (π i) t) :
    IsDirectedRelLink I N ξ' L := by
  obtain ⟨⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩, h'⟩ := h
  refine ⟨⟨n, m, b, a, ⟨⟨fun i => δ (π i), fun i => hδ _, hp.reindex π fun i t ht =>
    hξ i _ (abs_le.1 ?_)⟩, ht⟩, hL⟩, Directed.IsRelLink.reindex h' π hξ⟩
  rw [abs_mul, hδ, one_mul]
  exact abs_le.2 ht

end Skein
