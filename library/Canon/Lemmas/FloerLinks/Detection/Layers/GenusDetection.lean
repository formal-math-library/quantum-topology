/-
Layered presentations of knots in the grading of the genus give rational genus detection.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.FloerLinks.Detection.Layers.Presentation
import Canon.Lemmas.Grid.TileSurface.LayeredSystemRat

/-!
# Genus detection from layered presentations

Both signed counts of a layered presentation of a knot are nonzero, so rational hat grid homology
is not zero in half its double grading
(`FloerLinks.Detection.LayeredPresentation.nontrivial_gridHomology`).  If every knot has one
whose double grading is twice the genus, this is detection of the genus over `ℚ` on every diagram
(`FloerLinks.Detection.genusDetection_of_layeredPresentation`).
-/

open scoped Manifold DirectSum
open Grid Grid.Cubical Metric

namespace FloerLinks.Detection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

open Classical in
/-- **Rational hat homology in the grading of a layered presentation of a knot is nonzero.** -/
theorem LayeredPresentation.nontrivial_gridHomology (P : LayeredPresentation K) {g : ℤ}
    (hg : P.doubleGrading = 2 * g) {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K)
    (S : SignAssignment n) (c : Fin n) :
    Nontrivial (⨁ d : ℤ, G.gridHomology ℚ S.sign {c} d fun _ => (g : ℚ)) := by
  obtain ⟨T, σ, a, hT, hσ, hsys⟩ := P.records.exists_isLayeredSystem P.isCurve P.chain
  exact hsys.nontrivial_directSum_gridHomology_rat P.presents hg
    (P.records.sum_sign_ne_zero_of_isExactSide P.injective P.solid P.mem_box P.inner P.used hT hσ
      P.exact_neg)
    (P.records.sum_sign_ne_zero_of_isExactSide P.injective P.solid P.mem_box P.inner P.used hT
      (fun t p => by simp only [Units.val_neg, neg_mul, hσ t p]) P.exact_pos) G hG S c

/-- **Rational genus detection**, granted layered presentations in the grading of the genus. -/
theorem genusDetection_of_layeredPresentation
    (h : ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ P : LayeredPresentation K', P.doubleGrading = 2 * (Knot.genus K' : ℤ))
    (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (G : Grid.Diagram n) (hG : G.Presents K') (S : SignAssignment n) (c : Fin n) :
    Nontrivial (⨁ d : ℤ, G.gridHomology ℚ S.sign {c} d fun _ => ((Knot.genus K' : ℕ) : ℚ)) := by
  obtain ⟨P, hP⟩ := h K'
  rw [← Int.cast_natCast (R := ℚ)]
  exact P.nontrivial_gridHomology hP G hG S c

end FloerLinks.Detection
