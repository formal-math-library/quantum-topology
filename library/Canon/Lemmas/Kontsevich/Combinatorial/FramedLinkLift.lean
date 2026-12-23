/-
The normalised combinatorial integral and the Kontsevich integral of a framed link.
-/
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.Kontsevich.FramedLinkInvariant

/-!
# From unframed series to the framed integral of a link

Both the normalised combinatorial integral and the integral of a framed link are the framed lifts
of their unframed images with the framings in degree one.  So they agree as soon as the unframed
image of the first is the final integral of the link and the self-writhes are its framings.

## Main result

* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_framedLinkIntegral_of_toReduced`.
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- Over `ℂ`, when the self-writhes are the framings of a link and the unframed image of the
normalised integral is the final integral of the underlying link, the normalised integral is the
integral of the framed link. -/
theorem normalizedCombinatorialIntegral_eq_framedLinkIntegral_of_toReduced
    {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare ℂ Φ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hw : ∀ c, L.framing c = D.selfWrithe c)
    (h : ChordDiagram.Space.Completed.toReduced ℂ k (D.normalizedCombinatorialIntegral Φ) =
      finalIntegral L.toLink) :
    D.normalizedCombinatorialIntegral Φ = framedLinkIntegral L := by
  have key : ∀ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      M.IsMorse → L.toLink.IsotopicB M →
        D.normalizedCombinatorialIntegral Φ = finalFramedIntegral M L.framing := by
    intro M hM hiso
    rw [eq_foldr_expTheta_toFramed (D.normalizedCombinatorialIntegral Φ)
      (D.normalizedCombinatorialIntegral_apply_zero h0 h1 hΦ)
      (D.comul_normalizedCombinatorialIntegral h0 h1 hΦ) (fun c => (L.framing c : ℂ) / 2)
      (fun c => by
        rw [D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ c, hw c, map_div₀, map_intCast,
          map_ofNat]),
      h, LinkInvariance.finalIntegral_eq_of_isotopic hiso, finalIntegral_of_isMorse hM,
      finalFramedIntegral_eq_foldr_toFramed]
  exact key _ (framedLinkIntegral.morsePosition L).2.2 (framedLinkIntegral.morsePosition L).2.1

end Kontsevich.ParenthesizedDiagram
