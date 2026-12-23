/-
The facts used of the theorem on triangles, from the parity of the ends of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleReduction
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly

/-!
# The facts used of the theorem on triangles

Invariance and exact triangles use of the theorem on triangles that for compatible levels the
triangle maps are filtered chain maps and associate up to filtered homotopy.  This is part of the
theorem, so it holds once the ends of the spaces of rectangles are evenly many.

## Main results

* `FloerAnalysis.MultiAnalyticData.triangleFacts_of_rectangles`: the facts from rectangles.
* `FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`: the facts.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **The facts on triangles from rectangles**: for generic paths and families the triangle maps
are filtered chain maps and associate up to filtered homotopy. -/
theorem triangleFacts_of_rectangles {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
    {z : Finset D.Surface} (hadm : D.IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hassoc : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ A, D.IsLevelSystem z A →
      ∀ i j l o, i < j → j < l → l < o → ∀ K₁ K₂ K₃ K₄, Δ.IsRegularFamily p J i j l K₁ →
      Δ.IsRegularFamily p J i l o K₂ → Δ.IsRegularFamily p J j l o K₃ →
      Δ.IsRegularFamily p J i j o K₄ → Δ.HasEvenAssociativityEnds z A J i j l o K₁ K₂ K₃ K₄) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts D z J K := by
  obtain ⟨-, -, P, hP, h⟩ :=
    Δ.triangles_and_associativity_of_rectangles hz hadm hvanish hp hp' hassoc
  refine ⟨P, hP, fun J hJ => ?_⟩
  obtain ⟨F, hF, hK⟩ := h J hJ
  exact ⟨F, hF, fun K K' hKF hK'F A hA =>
    ⟨fun i j l hij hjl => ((hK K K' hKF hK'F A hA).1 i j l hij hjl).2.1,
      (hK K K' hKF hK'F A hA).2 0 1 2 3 (by decide) (by decide) (by decide)⟩⟩

/-- **The facts on triangles hold for generic paths and families** of an admissible quadruple. -/
theorem holdsForGenericPaths_triangleFacts {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
    {z : Finset D.Surface} (hadm : D.IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts D z J K := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  exact Δ.triangleFacts_of_rectangles hadm hz hvanish hp hp'
    fun J hJ A hA i j l o hij hjl hlo K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄ =>
      Δ.hasEvenAssociativityEnds_of_regular hadm hz hp hp' hJ hA hij hjl hlo h₁ h₂ h₃ h₄ he

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

end
