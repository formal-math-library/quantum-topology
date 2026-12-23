import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing
import Canon.Published2.LevelDiagram.FramedLink

/-!
# Isotopies of the attaching tubes of 2-handles

The proofs on handle moves use isotopies of systems of tubes in a level of a four-manifold. These
are the isotopies of framed links there.

## Main results

* `Published2.Links.LevelDiagram.areIsotopicTubes_iff`: isotopic systems of tubes are isotopic
  framed links, and conversely.
-/

open HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace Published2.Links.LevelDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {m : ℕ}

/-- **Systems of tubes in a subset of a four-manifold are isotopic if and only if they are isotopic
as framed links in this subset.** -/
theorem areIsotopicTubes_iff {S : Set M} {T T' : Fin m → ℝ × ℂ → M} :
    AreIsotopicTubes S T T' ↔ Published2.LevelDiagram.AreIsotopic (𝓡 4) S T T' := by
  have h (U : Fin m → ℝ × ℂ → M) :
      IsTubeSystem S U ↔ Published2.LevelDiagram.IsFramedLink (𝓡 4) S U :=
    ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩⟩
  simp only [AreIsotopicTubes, Published2.LevelDiagram.AreIsotopic, h]
  exact exists_congr fun F ↦ and_left_comm

end Published2.Links.LevelDiagram
