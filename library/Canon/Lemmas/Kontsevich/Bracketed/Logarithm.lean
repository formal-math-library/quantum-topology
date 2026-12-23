import Canon.Lemmas.Checks.ConnectedElements
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.GroupLikeLog
import Canon.Lemmas.Jacobi.SingleChord
import Canon.Lemmas.Kontsevich.Bracketed.IntegralTerms

/-!
# The logarithm of the integral of a string link diagram

The logarithm of the integral is a series of connected diagrams. It begins in degree one, with the
linking numbers of the strings and half their framing numbers as the coefficients of the chords.

## Main results

* `FurtherNotions.BracketedIntegral.component_log_diagramIntegral_mem_connectedPart`: the terms are
  connected.
* `FurtherNotions.BracketedIntegral.component_one_log_diagramIntegral`: the first term.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace StrandChord GradedCompletion

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ} {Φ : CompletedChordAlgebra K (Fin 3)}

/-- **The logarithm of the integral of a diagram** is a series of connected diagrams. -/
theorem component_log_diagramIntegral_mem_connectedPart (hΦ : IsGroupLike Φ)
    (D : QTangleDecomposition (Fin m)) (n : ℕ) :
    component _ n (log (diagramIntegral Φ D)) ∈ FurtherTheory.connectedPart K _ := by
  have := algebraRat.charZero K
  exact (Checks.ConnectedElements.mem_connectedPart_iff (fun _ => .inl rfl) (fun _ => by simp) _).2
    (FurtherTheory.StringLinkIntegral.splitTensor_component_log
      (diagramIntegral_mem_groupLikeSeries hΦ D) (component_zero_diagramIntegral hΦ D) n)

/-- **The first term of the logarithm.** The coefficient of the chord between two strings is half
the sum of the signs of their crossings, which is their linking number; for the chord with both ends
on one string, it is half the writhe of the string. -/
theorem component_one_log_diagramIntegral (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {D : QTangleDecomposition (Fin m)} (hD : ∀ x, D.closed x = false) :
    component _ 1 (log (diagramIntegral Φ D)) =
      ∑ p : Fin m × Fin m with p.1 ≤ p.2, algebraMap ℚ K ((D.writhe p.1 p.2 : ℚ) / 2) •
        of K _ (SmallDiagram.strandChord p.1 p.2) := by
  rw [component_one_log, eq_sum_chordCount_smul (x := component _ 1 (diagramIntegral Φ D)) ?_]
  · exact Finset.sum_congr rfl fun p _ => by rw [chordCount_diagramIntegral hΦ hG hD]
  · rw [component_diagramIntegral, completedChordsToJacobi_apply]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (component_mem 1 (D.withNu Φ D.numMinima)))
    rintro _ ⟨E, hE, rfl⟩
    exact Submodule.subset_span ⟨chordTangle E, Fintype.card_fin 0,
      (degree_chordTangle E).trans hE, chordsToJacobi_of K _ E⟩

end FurtherNotions.BracketedIntegral

end
