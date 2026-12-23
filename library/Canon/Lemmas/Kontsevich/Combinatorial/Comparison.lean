/-
Associator independence and the comparison with the framed Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Assembly
import Canon.Lemmas.Kontsevich.Combinatorial.FieldTransfer
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# Associator independence and comparison with the framed Kontsevich integral

Without framing the integral of a diagram is the value of a plat, which does not depend on the
associator and over `ℂ` is the Kontsevich integral of the presented link.  The framing lift then
gives the same for the framed integrals, and the transfer of coefficients gives the invariance
over every field of characteristic zero.

## Main results

* `Kontsevich.ParenthesizedDiagram.Presents.combinatorialIntegral_eq`.
* `Kontsevich.ParenthesizedDiagram.Presents.normalized_eq_framedLinkIntegral`.
* `Kontsevich.ParenthesizedDiagram.Presents.normalized_eq_of_isotopicB`.
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open ChordDiagram (Space)

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k}

/-- **Associator independence.**  Over a field of characteristic zero two associators with
coproduct equal to their square and without term of degree one give the same integral and the
same normalised integral. -/
theorem Presents.combinatorialIntegral_eq {K : Type*} [Field K] [CharZero K]
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    {Φ Φ' : CompletedChordAlgebra K (Fin 3)}
    (hΦ : IsAssociator K Φ) (h1 : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ = 0)
    (hc : IsComulSquare K Φ) (hΦ' : IsAssociator K Φ')
    (h1' : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ' = 0) (hc' : IsComulSquare K Φ') :
    D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' ∧
      D.normalizedCombinatorialIntegral Φ = D.normalizedCombinatorialIntegral Φ' :=
  ⟨D.combinatorialIntegral_eq_of_toReduced_eq hΦ.component_zero h1 hc hΦ'.component_zero h1' hc'
      (hD.toReduced_combinatorialIntegral_eq hΦ hΦ'),
    D.normalizedCombinatorialIntegral_eq_of_toReduced_eq D hΦ.component_zero h1 hc
      hΦ'.component_zero h1' hc' (fun _ => rfl)
      (D.toReduced_normalizedCombinatorialIntegral_eq hΦ'.component_zero hΦ.component_zero
        (hD.toReduced_combinatorialIntegral_eq hΦ' hΦ) (toReduced_humpValue_eq hΦ hΦ')).symm⟩

/-- **Comparison.**  Over `ℂ` the normalised integral of a presented framed link is its framed
Kontsevich integral. -/
theorem Presents.normalized_eq_framedLinkIntegral
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    {Ψ : CompletedChordAlgebra ℂ (Fin 3)} (hΨ : IsAssociator ℂ Ψ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Ψ = 0) (hc : IsComulSquare ℂ Ψ) :
    D.normalizedCombinatorialIntegral Ψ = framedLinkIntegral L :=
  D.normalizedCombinatorialIntegral_eq_framedLinkIntegral_of_toReduced hΨ.component_zero h1 hc L
    hD.1 (hD.toReduced_normalized_eq_finalIntegral hΨ)

/-- **Invariance.**  Over a field of characteristic zero two diagrams of isotopic framed links
with the same framings have the same normalised integral. -/
theorem Presents.normalized_eq_of_isotopicB {K : Type*} [Field K] [CharZero K]
    {D' : ParenthesizedDiagram k} {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.Presents L) (hD' : D'.Presents L') (hiso : L.toLink.IsotopicB L'.toLink)
    (hfr : L.framing = L'.framing) {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ)
    (h1 : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ = 0) (hc : IsComulSquare K Φ) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ :=
  D.normalizedCombinatorialIntegral_eq_of_complex D' hΦ h1 hc
    (fun c => by rw [← hD.1 c, ← hD'.1 c, hfr])
    (fun _ h => D.toReduced_normalizedCombinatorialIntegral_eq h.component_zero hΦ.component_zero
      (hD.toReduced_combinatorialIntegral_eq h hΦ) (toReduced_humpValue_eq hΦ h))
    (fun _ h => D'.toReduced_normalizedCombinatorialIntegral_eq h.component_zero hΦ.component_zero
      (hD'.toReduced_combinatorialIntegral_eq h hΦ) (toReduced_humpValue_eq hΦ h))
    fun Ψ hΨ => by
      rw [hD.toReduced_normalized_eq_finalIntegral hΨ, hD'.toReduced_normalized_eq_finalIntegral hΨ,
        LinkInvariance.finalIntegral_eq_of_isotopic hiso]

end Kontsevich.ParenthesizedDiagram
