import Canon.Lemmas.Kontsevich.Bracketed.MilnorInvariants
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelEquiv

/-!
# The tree parts of the two integrals of a string link

The Kontsevich integral of a string link in Morse position is an integral over its chords, and it
also depends on the places of the end points. The integral of a diagram with brackets on the end
points does not. Modulo diagrams with a cycle both carry the same information: they agree for two
string links up to the same degree.

## Main results

* `FurtherNotions.BracketedIntegral.forall_component_log_diagramIntegral_sub_mem_iff_stringLink`:
  two string links.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Forest Kontsevich StrandChord
open GradedCompletion
open FreeAlgebra (gradedPart)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T T' : TangleB m 0} {b : NonAssocWord Unit}
  {φ : GradedCompletion (gradedPart ℂ (Fin 2))} {D D' : QTangleDecomposition (Fin m)}

/-- **The two integrals of two string links.** For two string links in Morse position with the
framing numbers zero, the logarithms of the integrals of diagrams with the same brackets agree up to
the degree `k`, modulo diagrams with a cycle, exactly when those of the integrals over the chords
do. -/
theorem forall_component_log_diagramIntegral_sub_mem_iff_stringLink
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hT' : T'.IsStringLink p) (hM' : T'.IsMorse) (hD : IsStringLinkDiagram b T 0 D)
    (hD' : IsStringLinkDiagram b T' 0 D') {k : ℕ} :
    (∀ n ≤ k, component _ n (log (diagramIntegral (associatorOfSeries ℂ φ) D)) -
        component _ n (log (diagramIntegral (associatorOfSeries ℂ φ) D')) ∈ cyclePart ℂ _) ↔
      ∀ n ≤ k, component _ n (log (stringLinkIntegral T 0)) -
        component _ n (log (stringLinkIntegral T' 0)) ∈ cyclePart ℂ _ :=
  (forall_component_log_diagramIntegral_sub_mem_cyclePart_iff hφ hT hT' hD hD').trans
    (forall_component_log_sub_mem_iff_isMilnorInvariant_iff_of_exists_word hT hT' hM hM'
      (hT.exists_isZeroFramedLongitudeWord k) (hT'.exists_isZeroFramedLongitudeWord k)).symm

end FurtherNotions.BracketedIntegral

end
