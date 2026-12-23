import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.Kontsevich.Bracketed.DiagramIntegral
import Canon.Lemmas.Kontsevich.Bracketed.GroupLikeChords
import Canon.Lemmas.Kontsevich.Bracketed.TwistIntegral

/-!
# The first terms of the integral of a string link diagram

The integral of a diagram is group-like and begins with `1`, and in degree one it counts crossings.

## Main results

* `FurtherNotions.BracketedIntegral.diagramIntegral_mem_groupLikeSeries`: the integral is group-like.
* `FurtherNotions.BracketedIntegral.chordCount_diagramIntegral`: the term of degree one.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Strands StrandChord
open GradedCompletion

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} {Φ : CompletedChordAlgebra K (Fin 3)}

/-- The terms of the integral of a diagram. -/
theorem component_diagramIntegral (Φ : CompletedChordAlgebra K (Fin 3))
    (D : QTangleDecomposition (Fin m)) (d : ℕ) :
    component _ d (diagramIntegral Φ D) =
      (completedChordsToJacobi K (fun _ : Fin m => false) (D.withNu Φ D.numMinima)).1 d := by
  let Z := completedChordsToJacobi K (fun _ => false) (D.withNu Φ D.numMinima)
  exact PowerSeries.coeff_mk (R := TangleSpace K fun _ : Fin m => SiteKind.interval) d Z.1

/-- **The integral of a diagram is group-like.** -/
theorem diagramIntegral_mem_groupLikeSeries (hΦ : IsGroupLike Φ)
    (D : QTangleDecomposition (Fin m)) : diagramIntegral Φ D ∈ groupLikeSeries K (Fin m) :=
  mem_groupLikeSeries (D.isComulSquare_withNu hΦ.1 hΦ.2 _) (component_diagramIntegral Φ D)

/-- The integral of a diagram begins with `1`. -/
theorem component_zero_diagramIntegral (hΦ : IsGroupLike Φ) (D : QTangleDecomposition (Fin m)) :
    component _ 0 (diagramIntegral Φ D) = 1 := by
  have h := LMOExamples.component_zero_withNu D Φ hΦ.1 D.numMinima
  rw [component_diagramIntegral, completedChordsToJacobi_apply]
  refine (congrArg (chordsToJacobi K fun _ => false) (h.trans (map_one _).symm)).trans
    ((chordsToJacobi_of K _ 1).trans (of_chordTangle_one _))

/-- The coefficient of a chord in the integral of a diagram is half the sum of the signs of the
crossings of its two strings. -/
theorem chordCount_diagramIntegral (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {D : QTangleDecomposition (Fin m)} (hD : ∀ x, D.closed x = false) (i j : Fin m) :
    chordCount K _ i j (component _ 1 (diagramIntegral Φ D)) =
      algebraMap ℚ K ((D.writhe i j : ℚ) / 2) := by
  have h := D.chordCount_withNu hG.1 (component_one_of_isAssociator hΦ) D.numMinima i j
  rw [show D.closed = fun _ => false from funext hD] at h
  rw [component_diagramIntegral]
  exact h

end FurtherNotions.BracketedIntegral

end
