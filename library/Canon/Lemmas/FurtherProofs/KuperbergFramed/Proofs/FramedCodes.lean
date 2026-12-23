/-
Every framing has a framed Heegaard diagram.
-/
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramedClass

/-!
# Framed Heegaard diagrams of framings

Every framing of a closed connected oriented 3-manifold is homotopic to one that is presented by a
framed Heegaard diagram, so it has rotation and twist numbers.

## Main result

* `Kuperberg.exists_isFramedHeegaardCode`.
-/

open Manifold FurtherProofs.KuperbergFramed
open scoped Manifold ContDiff

namespace Kuperberg

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Every framing has a framed Heegaard diagram.** A framing of a closed connected 3-manifold is
homotopic to one for which some Heegaard diagram is a framed diagram that presents it. -/
theorem exists_isFramedHeegaardCode (hF : IsFraming o F) :
    ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (g : ℕ)
      (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c))
      (n t : Fin c → ℤ), FramingHomotopic o F F' ∧ (∃ G, IsPresentedFraming o F' G H₁ H₂ α β) ∧
        IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t := by
  obtain ⟨F₀, g, H₁, H₂, α, β, χ, hg, h₀⟩ := exists_isFramedIn o
  obtain ⟨F', hF', hp, c, lower, upper, n, t, hc⟩ := h₀.exists_framingHomotopic hg hF
  exact ⟨F', g, H₁, H₂, α, β, c, lower, upper, n, t, hF',
    isPresentedFraming_iff.2 ⟨⟨c, lower, upper, n, t, hc⟩, χ, hp⟩, hc⟩

end Kuperberg
