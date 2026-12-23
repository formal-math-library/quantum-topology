/-
The Kontsevich integral of a string link is the integral of its diagrams.
-/
import Canon.Lemmas.FurtherNotions.BracketedIntegral

/-!
# The integral of a string link from its diagrams

A string link with brackets on its end points and with framing numbers has diagrams, and the
integrals of all of them are the Kontsevich integral of the string link.

## Main result

* `Kontsevich.bracketedIntegral_eq_iff`: the integrals of the diagrams.
-/

open FiniteTypeFoundations Jacobi FurtherNotions.BracketedIntegral StrandChord

namespace Kontsevich

/-- A series is the integral of the string link `T` with the framing numbers `w` and the brackets
`b` if and only if it is the integral of a diagram of `T` with these numbers and brackets. -/
theorem bracketedIntegral_eq_iff {K : Type*} [Field K] [Algebra ℚ K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} {m : ℕ} {p : Fin m → ℝ}
    {T : TangleB m 0} {b : NonAssocWord Unit} (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hb : b.length = m) {w : Fin m → ℤ}
    {Z : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))} :
    bracketedIntegral hφ hT hb w = Z ↔
      ∃ D, IsStringLinkDiagram b T w D ∧ diagramIntegral (associatorOfSeries K φ) D = Z := by
  have h {D} (hD : IsStringLinkDiagram b T w D) :=
    FurtherNotions.bracketedIntegral_eq_diagramIntegral hφ hT hb hD
  refine ⟨fun hZ => ?_, fun ⟨D, hD, hZ⟩ => (h hD).trans hZ⟩
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb w
  exact ⟨D, hD, (h hD).symm.trans hZ⟩

end Kontsevich
