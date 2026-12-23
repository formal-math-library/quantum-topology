/-
The Kontsevich integral of a framed link from a diagram and the Knizhnik–Zamolodchikov associator.
-/
import Canon.LMO.Invariant
import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.StrandChord.KohnoDrinfeld

/-!
# Integrals of framed links from diagrams and the Knizhnik–Zamolodchikov associator

The framed Kontsevich integral of a framed link, and its modification by one more `ν` on every
component, are those of any diagram of the link, computed with the Knizhnik–Zamolodchikov
associator.

## Main results

* `Kontsevich.ParenthesizedDiagram.humpValue_eq_framedIntegral_hump`: the value at the hump.
* `Kontsevich.ParenthesizedDiagram.Presents.framedLinkIntegral_eq`.
* `Kontsevich.ParenthesizedDiagram.Presents.modifiedIntegral_eq`.
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra

noncomputable section

namespace Kontsevich.ParenthesizedDiagram

/-- For an associator over `ℂ` whose coproduct is its square the value at the hump is the framed
integral of the hump with framing zero. -/
theorem humpValue_eq_framedIntegral_hump {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) (hc : IsComulSquare ℂ Ψ) :
    humpValue Ψ = framedIntegral Kontsevich.hump 0 := by
  have h0 := hΨ.component_zero
  have h1 := FiniteTypeFoundations.component_one_of_isAssociator hΨ
  have h := eq_foldr_expTheta_toFramed (humpValue Ψ)
    ((humpValue_apply_zero h0).trans
      ((ChordDiagram.Space.ofWords_of_isCode ℂ ChordDiagram.isCode_empty).trans
        ChordDiagram.Space.one_eq_of.symm).symm)
    (isComulSquare_humpValue h0 hc) (fun _ => 0)
    (fun c => by rw [Subsingleton.elim c 0]; exact onlyOn_humpValue_one h0 h1)
  rw [h, toReduced_humpValue_eq_integral_hump hΨ, framedIntegral_hump_zero_eq_toFramed]
  have he : framedIntegral.expTheta (0 : ℂ) = 1 := by
    funext d
    apply Subtype.ext
    change ((0 : ℂ) ^ d / (d.factorial : ℂ)) • ChordDiagram.Space.of ℂ
      (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    rw [ChordDiagram.Space.Completed.one_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [if_neg hd.ne', zero_pow hd.ne', zero_div, zero_smul]
  rw [List.finRange_succ, List.finRange_zero]
  simp only [List.map_nil, List.foldr_cons, List.foldr_nil, he,
    ChordDiagram.Space.Completed.connectedSum_one]

variable {k : ℕ} {D : ParenthesizedDiagram k}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The framed Kontsevich integral of a framed link is the normalised combinatorial integral of
every diagram of the link, with the Knizhnik–Zamolodchikov associator. -/
theorem Presents.framedLinkIntegral_eq (hD : D.Presents L) :
    framedLinkIntegral L = D.normalizedCombinatorialIntegral kzAssociator :=
  (hD.normalized_eq_framedLinkIntegral kzAssociator_isAssociator
    (FiniteTypeFoundations.component_one_of_isAssociator kzAssociator_isAssociator)
    (isComulSquare_evalChords ℂ _ Associator.isDrinfeldAssociator_phi.groupLike)).symm

/-- The modified integral of a framed link is the combinatorial integral of every diagram of the
link, with the Knizhnik–Zamolodchikov associator, the power `ν ^ (m + 1)` joined to every component
with `m` maxima. -/
theorem Presents.modifiedIntegral_eq (hD : D.Presents L) :
    LMO.modifiedIntegral L = (List.finRange k).foldr
      (fun c x => ChordDiagram.Space.Completed.connectedSum c
        (Ring.inverse (humpValue kzAssociator) ^ (D.numMaxima c + 1)) x)
      (D.combinatorialIntegral kzAssociator) := by
  rw [LMO.modifiedIntegral, hD.framedLinkIntegral_eq, normalizedCombinatorialIntegral,
    ← ChordDiagram.Space.Completed.foldr_connectedSum_mul, LMO.modifiedIntegral.nu,
    ← humpValue_eq_framedIntegral_hump kzAssociator_isAssociator
      (isComulSquare_evalChords ℂ _ Associator.isDrinfeldAssociator_phi.groupLike)]
  simp only [pow_succ']

end Kontsevich.ParenthesizedDiagram

end
