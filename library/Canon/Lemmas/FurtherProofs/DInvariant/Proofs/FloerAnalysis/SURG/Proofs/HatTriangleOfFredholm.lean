import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleModels

/-!
# The surgery triangle, assembled

The invariances and the models of the surgery triangle all rest on the theorem on triangles and on
the linearised equation of triangles at the complex structure.  So these two give the surgery
exact triangle.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.exists_hat_triangle_of_fredholm`: diagrams and
  the exact triangle. -/

open Set Manifold3 HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

/-- **The surgery triangle**, from the theorem on triangles, where the linearised equations of
triangles are Fredholm with the index of the class. -/
theorem exists_hat_triangle_of_fredholm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    {o₀ : Manifold.Orientation (𝓡 3) M₀}
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ((∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
      (∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
      ∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D)) ∧
    HasHatTriangle oY o₀ o₁ :=
  exists_hat_triangle_of_steps htri (fun F => hasTriangleModels_of_fredholm F hp hp' hfred)
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm hp hp' hfred))
    (HS.areEquivalent_of_triangles hp hp' hfred htri) h₀ h₁

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
