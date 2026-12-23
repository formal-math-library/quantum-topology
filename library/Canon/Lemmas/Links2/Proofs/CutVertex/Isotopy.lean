/-
Isotopies between cut systems of smooth curves.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Published2.CutSystem.Isotopy

/-!
# Isotopic cut systems

In the proofs two maximal cut systems of smooth curves on a surface differ by an isotopy step when
an isotopy of the surface with compact support carries the curves of the first to those of the
second, in some order.  This is the official relation between the systems of their images.

## Main statement

* `Published2.Links.CutVertexIsotopy.isIsotopyStep_iff`
-/

open scoped Manifold

namespace Published2.Links.CutVertexIsotopy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}

/-- Two maximal cut systems of smooth curves, on any surface, differ by an isotopy step exactly when
the systems of the images of their curves are isotopic. -/
theorem isIsotopyStep_iff {x y : Canon.CutVertex n F} :
    x.IsIsotopyStep y ↔
      CutSystem.IsIsotopic (𝓡 2) (fun i => (x.curve i).range) fun i => (y.curve i).range := by
  constructor
  · rintro ⟨h, σ, hh, hσ⟩
    obtain ⟨Φ, hΦ, rfl⟩ := Manifold.canonIsCompactlyIsotopicToId_iff.1 hh
    exact ⟨Φ, σ, hΦ, hσ⟩
  · rintro ⟨Φ, σ, hΦ, hσ⟩
    exact ⟨_, σ, Manifold.canonIsCompactlyIsotopicToId_iff.2 ⟨Φ, hΦ, rfl⟩, hσ⟩

end Published2.Links.CutVertexIsotopy
