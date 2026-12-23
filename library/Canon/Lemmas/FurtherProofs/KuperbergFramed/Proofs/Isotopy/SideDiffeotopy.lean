/-
Diffeotopies of the surface of a stage, extended to the manifold near the surface.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CollarDiffeotopy

/-!
# Diffeotopies of the surface extended to the manifold

A diffeotopy of the surface of a stage extends to one of the manifold that keeps the two sides and
does not move the points near those which stay on the surface.

## Main results

* `exists_sideDiffeotopy`: the extension.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {X : Canon.ClosedOrientedManifold 3} {A : Stage X}

/-- **The extension of a diffeotopy of the surface**, which keeps the side and rests near the points
where the diffeotopy rests. -/
theorem exists_sideDiffeotopy (hside : IsSide A.side)
    {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => (Φ p.1).symm p.2)
    (h0 : ∀ x, Φ 0 x = x) {O : Set A.diagram.Surface} (hO : IsOpen O)
    (hfix : ∀ t, ∀ x ∈ O, Φ t x = x) :
    ∃ F : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × X.carrier => F p.1 p.2) ∧
      (∀ q, F 0 q = q) ∧ (∀ t q, F t q ∈ A.side ↔ q ∈ A.side) ∧
      (∀ t x, F t (A.map x) = A.map (Φ t x)) ∧
      ∃ W : Set X.carrier, IsOpen W ∧ A.map '' O ⊆ W ∧ ∀ t, ∀ q ∈ W, F t q = q := by
  obtain ⟨C, hC, hCi, hC0, hCU⟩ := Link.exists_collar_of_embedding hside A.placed.isEmbedding
    A.placed.contMDiff A.placed.injective_mfderiv A.placed.range_eq
  have : CompactSpace A.diagram.Surface :=
    (⟨A.placed.isEmbedding, A.placed.range_eq ▸ isClosed_frontier⟩ :
      IsClosedEmbedding A.map).compactSpace
  obtain ⟨F, hF, hF0, hF1, hF2, hF3⟩ := exists_collarDiffeotopy hC hCi hΦ hΦ' h0
  refine ⟨F, hF, hF0, fun t q => ?_, fun t x => ?_, C '' (O ×ˢ univ),
    hC.isOpenMap _ (hO.prod isOpen_univ), ?_, ?_⟩
  · by_cases hq : q ∈ range C
    · obtain ⟨⟨x, s⟩, rfl⟩ := hq
      obtain ⟨t', ht'⟩ := hF2 t x s
      rw [ht', hCU, hCU]
    · rw [hF3 t q hq]
  · rw [← hC0, ← hC0, hF1]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, mem_univ _⟩, hC0 x⟩
  · rintro t _ ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩
    obtain ⟨t', ht'⟩ := hF2 t x s
    rw [ht', hfix t' x hx]

end FurtherProofs.KuperbergFramed
