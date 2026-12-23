import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.BP.MoveInputsOfSteps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTheorem

/-!
# The surgery triangle from its inputs

Invariance under isotopies, handleslides and stabilisations, the theorem on triangles for
quadruples and the models of the surgery triangle give the surgery exact triangle; independence of
the complex structure, connection by moves and the square of the differential are proved.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.exists_hat_triangle_of_inputs`: diagrams and the
  exact triangle. -/

open Set Manifold3 HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

/-- **The surgery triangle from its inputs.** -/
theorem exists_hat_triangle_of_inputs
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    {o₀ : Manifold.Orientation (𝓡 3) M₀}
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hstab : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface) →
      D'.IsAdmissible ∧ ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hlevels : ∀ (M : MultiDiagram 4) (_ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) → ∃ A, M.IsLevelSystem z A)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
    (hmodels : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] {t : ℕ} (F : TriangleFrame S t), HasTriangleModels F)
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ((∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
      (∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
      ∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D)) ∧
    HasHatTriangle oY o₀ o₁ :=
  ⟨exists_triangle_admissibleDiagrams h₀ h₁,
    hasHatTriangle_of_models
      (BP.moveInputs_of_steps hiso hslide hstab
        areEquivalentForGenericPaths_of_offCurves)
      (fun M _ _ _ _ _ _ o D D' => (moves_connect_pointed_diagrams_proved o).2.2 D D')
      (fun D hD A => by
        obtain ⟨G, hGδ, hG, hP⟩ :=
          hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
        exact ⟨G, hGδ, hG, fun J hJ => (hP J hJ).2.2.1⟩)
      hlevels htri hmodels h₀ h₁⟩

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
