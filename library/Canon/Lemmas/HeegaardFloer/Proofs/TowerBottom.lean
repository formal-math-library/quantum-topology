/-
The bottom of the tower read from one Heegaard diagram is the correction term.
-/
import Canon.HeegaardFloer.CorrectionTerm.Proofs
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Choice
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# The bottom of the tower and the correction term

The correction term `d(Y, t)` of a rational homology sphere is the least degree of an element of
infinite order of `HF⁺(Y, t)` that comes from `HF^∞(Y, t)`.  Read from one Heegaard diagram, for one
system of orientations and one generic path of almost complex structures, this least degree is
already `d(Y, t)`.

## Main result

* `FloerAnalysis.holdsForGenericPath_isTowerBottom_iff`
-/

open scoped Manifold ContDiff
open HeegaardFloer

namespace FloerAnalysis

/-- On every diagram of positive genus of a rational homology sphere, for every system of
orientations and a generic path, a number is the bottom of the tower of `HF⁺(Y, t)` exactly when it
is the correction term `d(Y, t)`. -/
theorem holdsForGenericPath_isTowerBottom_iff {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {D : AnalyticDiagram o} (hD : 0 < D.genus) (or : D.Orientations)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => ∀ d : ℚ, IsTowerBottom or J t d ↔ IsCorrectionTerm o t d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨-, ⟨deg, hdeg⟩, -, h, -, -⟩ := correctionTerm_wellDefined_proved Y o hY
  obtain ⟨-, d₀, h₀, h₁⟩ := h t
  refine AnalyticDiagram.holdsForGenericPath_mono ((h₁ deg hdeg D hD fun f =>
    RationalGrading.isAdmissibleFor hY D f t).2 or) ?_
  rintro J ⟨-, M, hM, a, -, -, -, -, -, hJ⟩ d
  rw [h₀ d]
  exact ⟨fun hd => FloerTheory.CorrectionTermTests.isTowerBottom_unique hd hJ, fun hd => hd ▸ hJ⟩

end FloerAnalysis
