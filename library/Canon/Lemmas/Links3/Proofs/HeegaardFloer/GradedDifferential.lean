import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GradedTower
import Canon.Published3.HeegaardFloer.GradedDifferential

/-!
# The relative grading of the complex `CF^∞`

The proofs on the tower ask that the counts of a differential lower the degree of the pairs of a
generator and an integer by one. This is the official relative grading of these pairs.

## Main results

* `Published3.Links.GradedDifferential.isGradedBy_iff`
-/

open HeegaardFloer FurtherProofs.RationalSurgery.FloerAnalysis
open scoped Manifold ContDiff

namespace Published3.Links.GradedDifferential

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {G : Set D.Generator}

/-- **The condition of the proofs** on the counts of a differential: the differential does not raise
the integers, and it lowers the relative grading by one. -/
theorem isGradedBy_iff {R : Type*} [CommRing R] {c : G → G → ℤ → R}
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0}) :
    GradedTower.IsGradedBy c (fun x => M.1 x) ↔
      ∀ x y i j, c x y (i - j) ≠ 0 → j ≤ i ∧ infinityRelativeDegree M (x, i) (y, j) = 1 := by
  refine ⟨fun h x y i j hc => ⟨?_, ?_⟩, fun h => ⟨fun x y n hn => ?_, fun x y n hc => ?_⟩⟩
  · exact sub_nonneg.1 (not_lt.1 fun hn => hc (h.eq_zero_of_neg x y _ hn))
  · have := h.degree_eq x y _ hc
    rw [infinityRelativeDegree]
    linarith
  · by_contra hc
    exact hn.not_ge (h x y n 0 (by rwa [sub_zero])).1
  · have := (h x y n 0 (by rwa [sub_zero])).2
    rw [infinityRelativeDegree] at this
    linarith

end Published3.Links.GradedDifferential
