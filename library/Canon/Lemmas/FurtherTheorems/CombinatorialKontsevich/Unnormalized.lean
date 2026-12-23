/-
The combinatorial integral of a diagram of a Morse link is its Kontsevich integral.
-/
import Canon.Lemmas.StatementNotions.Kontsevich.AnyAssociator

/-!
# The combinatorial and the analytic integral without normalisation

Neither integral is an invariant of isotopy: both are joined with the value at the hump whenever a
component gets a new pair of critical points.  So they agree for a diagram and a Morse link as soon
as the diagram presents the link and has as many maxima on every component.

* `FurtherTheorems.CombinatorialKontsevich.toReduced_combinatorialIntegral_eq_integral`.
-/

open scoped Manifold
open ChordDiagram Kontsevich StrandChord
open Kontsevich.ParenthesizedDiagram (humpValue toReduced_humpValue_eq_integral_hump)

namespace FurtherTheorems.CombinatorialKontsevich

variable {k : ℕ} {D : ParenthesizedDiagram k}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- **The combinatorial integral is the Kontsevich integral.**  Let a diagram present a link, and
let a Morse link `K` isotopic to it have on every component twice as many critical points as the
diagram has maxima.  Then, without framing, the combinatorial integral of the diagram is the
Kontsevich integral of `K`, for every associator. -/
theorem toReduced_combinatorialIntegral_eq_integral (hD : D.Presents L) {K : Link3 k}
    (hK : K.IsMorse) (hiso : L.toLink.IsotopicB K)
    (hmax : ∀ c, numCritical K c = 2 * D.numMaxima c) {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) :
    Space.Completed.toReduced ℂ k (D.combinatorialIntegral Ψ) = integral K := by
  rw [← StatementNotions.CombinatorialKontsevich.foldr_connectedSum_normalizedCombinatorialIntegral D
      hΨ.component_zero, Space.Completed.toReduced_foldr_connectedSum,
    hD.toReduced_normalized_eq_finalIntegral hΨ, LinkInvariance.finalIntegral_eq_of_isotopic hiso,
    finalIntegral_of_isMorse hK, integral_eq_foldr_ofMorse K]
  simp only [Space.Completed.toReduced_pow, toReduced_humpValue_eq_integral_hump hΨ,
    finalIntegral.numMaxima, hmax, Nat.mul_div_cancel_left _ two_pos]

end FurtherTheorems.CombinatorialKontsevich
