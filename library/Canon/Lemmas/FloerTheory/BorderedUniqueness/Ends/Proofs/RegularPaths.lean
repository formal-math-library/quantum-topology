/-
Paths of almost complex structures that are regular in both readings.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.DualData
import Canon.Lemmas.FloerApplications.Based.TR.DiscIndex
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerAnalysis.ISO.DualPath

/-!
# Paths regular both ways

A generic path is regular for the discs of a diagram, and its reverse for those of the diagram with
the two families of circles exchanged.

## Main results

* `FloerTheory.BorderedUniqueness.holdsForGenericPath_isRegularBothWays`: generic regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FarFloer.Based SymmetricProductSpace

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram}

/-- The endpoints of a Whitney disc lie on both tori. -/
theorem endpoints_mem {X : Type} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  let p : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let q : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  rw [← h₁ p rfl, ← h₂ q rfl]
  exact ⟨⟨h₃ p (by simp [p]) (by simp [p]), h₄ p (by simp [p]) (by simp [p])⟩,
    ⟨h₃ q (by simp [q]) (by simp [q]), h₄ q (by simp [q]) (by simp [q])⟩⟩

/-- **Paths regular both ways are generic.** -/
theorem holdsForGenericPath_isRegularBothWays (A : AnalyticData D) :
    A.HoldsForGenericPath (IsRegularBothWays D) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h₁ : A.HoldsForGenericPath fun J => ∀ x y u,
      IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J u → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 4 J (TR.lowerTorus D) (TR.upperTorus D) x y u :=
    TR.holdsForGenericPath_regularDiscs A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)) fun J hJ x y u hu hhol hne => by
        obtain ⟨hx, hy⟩ := endpoints_mem hu
        exact hJ ⟨x, hx⟩ ⟨y, hy⟩ u ⟨hu, hhol⟩ hne
  have h₂ : (dualData A).HoldsForGenericPath fun J => ∀ x y u,
      IsWhitneyDisk (TR.upperTorus D) (TR.lowerTorus D) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J u → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 4 J (TR.upperTorus D) (TR.lowerTorus D) x y u :=
    TR.holdsForGenericPath_regularDiscs (dualData A) hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs (dualData A)))
      fun J hJ x y u hu hhol hne => by
        obtain ⟨hx, hy⟩ := endpoints_mem hu
        exact hJ ⟨x, hx⟩ ⟨y, hy⟩ u ⟨hu, hhol⟩ hne
  exact NearlySymmetricData.HoldsForGenericPath.and h₁ (Duality.holdsForGenericPath_reverse h₂)

end FloerTheory.BorderedUniqueness
