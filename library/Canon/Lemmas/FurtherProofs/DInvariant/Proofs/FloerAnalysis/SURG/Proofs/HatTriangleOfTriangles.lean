import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.HatTriangleOfFredholm

/-!
# The surgery triangle from the theorem on triangles

The linearised equations of triangles at the complex structure are Fredholm with the index of the
class, so the surgery exact triangle rests on the theorem on triangles alone.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.exists_hat_triangle_of_triangles`: diagrams and
  the exact triangle. -/

open Set Manifold3 HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

/-- **The surgery triangle**, from the theorem on triangles. -/
theorem exists_hat_triangle_of_triangles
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
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  exists_hat_triangle_of_fredholm (p := 3) (by norm_num) (by norm_num)
    (fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath (by norm_num) (by norm_num) hij hjl hil 1)
    htri h₀ h₁

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
