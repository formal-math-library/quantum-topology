/-
Contact diagrams with slowly climbing upper circles on the double of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Bands
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.ContactPair

/-!
# Contact diagrams on the double of a page

On the double of a page a smooth diagram, with the circles of the climbing arcs as lower circles and
slowly climbing upper circles, is a contact diagram of the structures that the book supports.

## Main results

* `FurtherProofs.ContactClass.IsSlowHeight.isContactPair_of_isPageBands`
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery (graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- On a Riemann surface with the bands of the strips, a smooth diagram with slowly climbing upper
circles is a contact diagram. -/
theorem IsSlowHeight.isContactPair_of_isPageBands {S X : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {κ ε k : ℝ} (hs : IsSlowHeight κ ε k) (h : IsTurnedBook o T ρ H)
    (hα : Manifold3.IsSupportingOpenBook o α L ρ)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {d : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem ρ T δ F)
    {G₁ G₂ : Fin d → ℝ × ℝ → S} (hG₁ : IsPageBands C Φ F (H π) G₁)
    (hG₂ : IsPageBands C Φ F (H (-π)) G₂) {z : S}
    (hsd : Diag.IsSmoothDiagram (-o) d 1 oX C {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}
      (fun i : Fin d => Φ ∘ graphCircle (G₁ i) fun t => -Real.cos t / 2)
      (fun i : Fin d => Φ ∘ graphCircle (G₂ i) (slowHeight κ ε k)) (fun _ => Φ z) ∧
      Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, slowArc (F i) κ ε k) ≃ₜ
        Metric.ball (0 : ℂ) 1))
    (hsph : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2) ∩
        torus (range ∘ fun i => graphCircle (G₂ i) (slowHeight κ ε k)) → ∀ z, u z = u 0)
    (hz : Diag.level C (Φ z) ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    IsContactPair o α (fun x => Diag.level C (Φ x)) {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}
      (fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2)
      (fun i => graphCircle (G₂ i) (slowHeight κ ε k)) z
      (fun i => G₂ i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) := by
  have hK₁ : IsHalfTurn ρ T (H π) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  refine hs.isContactPair hα h.isPageTurn hF hsd.2 (hsd.1.isComplexHeegaardDiagram hoS hΦ) hsph
    (fun i => hG₁.range_graphCircle hF hK₁ i fun x => -x / 2) (fun i => ?_) hz fun i => ?_
  · refine (hG₂.range_graphCircle hF hK₂ i fun x => κ + ε * (k - x)).trans ?_
    rw [h.image_turn_neg_pi]
    rfl
  · have hc := (crossShift_spec hs.crossHeight_eq.2).2.1.le (mem_image_of_mem _
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
    rw [crossShift_half] at hc
    refine (hG₂.apply_eq i _).trans ?_
    rw [← crossHeight, hs.crossAngle_eq]
    exact (turnBand_pi_mul hF hK₂ i hc _).1

end FurtherProofs.ContactClass
