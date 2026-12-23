/-
The hat complex under isotopies and slides of valid doubly pointed diagrams.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.ISO.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.HandleslideModels

/-!
# The hat complex along the moves of valid diagrams

The square of the hat differential is zero for generic paths of an admissible diagram.  With it
the hat invariance under isotopies of valid doubly pointed diagrams, which are admissible, and the
comparisons of slides rest only on independence of the complex structure, the theorem on
triangles and the models.

## Main results

* `FloerAnalysis.MinusMoves.holdsForGenericPath_hatSquare`: the square is zero.
* `FloerAnalysis.MinusMoves.hatIsotopy_of_triangles`: isotopies keep the hat complex.
* `FloerAnalysis.MinusMoves.hasSlideComparison_of_triangles`: the comparisons of slides.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The square of the hat differential is zero for generic paths. -/
theorem holdsForGenericPath_hatSquare (D : PointedDiagram) (hD : D.IsAdmissible)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0 := by
  obtain ⟨G, hGδ, hG, hP⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
  exact ⟨G, hGδ, hG, fun J hJ => (hP J hJ).2.2.1⟩

variable
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)

include htri in
/-- **Isotopies keep the hat complex** of valid diagrams, given independence of the complex
structure, the theorem on triangles and the band models. -/
theorem hatIsotopy_of_triangles
    (hind : ∀ (D D' : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
      ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))
    (hmodels : Isotopy.HasBandModels) (P Q : DoublyPointed) (hP : P.IsValid) (hQ : Q.IsValid)
    (h : P.D.IsIsotopic {P.z} Q.D {Q.z}) (A : AnalyticData P.D) (A' : AnalyticData Q.D) :
    AreHatEquivalentForGenericPaths A {P.z} A' {Q.z} :=
  Isotopy.areEquivalent_of_isIsotopic hind holdsForGenericPath_hatSquare htri hmodels
    hP.isRigid.notMem_range hP.isAdmissible hQ.isAdmissible
    (by rw [Finset.coe_singleton, Finset.coe_singleton]; exact h) A A'

include htri in
/-- **The comparisons of slides**, given the theorem on triangles and the models. -/
theorem hasSlideComparison_of_triangles
    {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop}
    (hmodels : HasMinusModels Good) (P Q : DoublyPointed)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hP : P.IsValid) (hQ : Q.IsValid)
    (hw : e '' range P.D.w = range Q.D.w) (hez : e '' {P.z} = {Q.z})
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper) :
    DoublyPointed.HasSlideComparison DoublyPointed.IsValid Good P Q :=
  hasSlideComparison_of_models holdsForGenericPath_hatSquare htri hmodels P Q e hP hQ hw hez hl hu

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves
