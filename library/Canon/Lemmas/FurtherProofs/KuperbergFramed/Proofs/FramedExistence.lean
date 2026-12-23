/-
Every closed connected oriented 3-manifold has a framed Heegaard diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramedIn
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcMonodromy
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookArcDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookSurgery
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunBookDiagram

/-!
# Framed diagrams of every 3-manifold

A closed connected oriented 3-manifold is the open book of a pure braid, and an open book has a
framed Heegaard diagram which presents a framing.

## Main result

* `FurtherProofs.KuperbergFramed.exists_isFramedIn`.
-/

open FurtherProofs.KuperbergHennings
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- **Every closed connected oriented 3-manifold has a framed diagram** of positive genus. -/
theorem exists_isFramedIn {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [ConnectedSpace M] (o : Manifold.Orientation I M) :
    ∃ (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ) (H₁ H₂ : Set M)
      (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M), 0 < g ∧
      IsFramedIn o F H₁ H₂ α β χ := by
  obtain ⟨n, w, hn, hw, _, _, _, hN⟩ := exists_isSurgery_and_forall_isOrientedBook (by simp) o
  obtain ⟨_, _, _, _, m, _, _, _, _, _, hΨ, _, hb⟩ := exists_isArcCode hw
  obtain ⟨D⟩ := nonempty_trivialBookDiagram n
  obtain ⟨Y, hY, hD⟩ := D.exists_hasArcDiagram hn hΨ
  obtain ⟨φ, hφ⟩ := hN Y (hb Y hY)
  obtain ⟨F, H₁, H₂, α, β, N', T, -, -, -, -, h₁, ⟨χ, h₂⟩, -⟩ := hD.map_diffeomorph φ hφ
  exact ⟨F, n, H₁, H₂, α, β, χ, hn, h₂, m, _, _, _, _, h₁⟩

end FurtherProofs.KuperbergFramed
