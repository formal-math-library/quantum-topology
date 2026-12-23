import Canon.Lemmas.Kontsevich.Bracketed.Examples
import Canon.Lemmas.Kontsevich.Bracketed.FallingStrands
import Canon.Lemmas.Kontsevich.Bracketed.Places
import Canon.Lemmas.Kontsevich.Bracketed.Rebracket
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkIntegralLog

/-!
# The logarithm of the integral of vertical strands and of a full twist

## Main results

* `FurtherNotions.BracketedIntegral.exists_toFramedTangleB_eq`: string links with given parentheses.
* `FurtherNotions.BracketedIntegral.stringLinkIntegralLog_of_verticalStrands`: vertical strands.
* `FurtherNotions.BracketedIntegral.stringLinkIntegralLog_of_presents_fullTwist`: full twists.
-/

open FiniteTypeFoundations Jacobi Kontsevich StrandChord TangleB

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}
  (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) {m : ℕ} {p : Fin m → ℝ}

/-- **Every framed string link can have any parentheses on its ends.** -/
theorem exists_toFramedTangleB_eq {L : FramedTangleB m 0} (hL : L.toTangleB.IsStringLink p)
    {u v : NonAssocWord Bool} (hu : Level.signList u = List.replicate m true)
    (hv : Level.signList v = List.replicate m true) :
    ∃ T : FramedParenthesizedTangleB m 0, T.toFramedTangleB = L ∧ T.topParen = u ∧ T.botParen = v :=
  ⟨⟨L, u, v, hu.trans (faceWord_eq_replicate hL true).symm,
    hv.trans (faceWord_eq_replicate hL false).symm⟩, rfl, rfl, rfl⟩

/-- A string link whose strands fall can have the framing numbers zero and any parentheses on its
ends. -/
theorem exists_toTangleB_eq_of_falls {S : TangleB m 0} (hF : Falls S) (hS : S.IsStringLink p)
    {u v : NonAssocWord Bool} (hu : Level.signList u = List.replicate m true)
    (hv : Level.signList v = List.replicate m true) :
    ∃ T : FramedParenthesizedTangleB m 0, T.toTangleB = S ∧ (∀ i, T.framingNumber i = 0) ∧
      T.topParen = u ∧ T.botParen = v := by
  obtain ⟨L, rfl, hf⟩ := hF.exists_framed 0
  obtain ⟨T, rfl, h⟩ := exists_toFramedTangleB_eq hS hu hv
  exact ⟨T, rfl, by simpa using hf, h⟩

/-- **Vertical strands** with the zero framing and the same parentheses at the top and at the bottom
have the logarithm `0`. -/
theorem stringLinkIntegralLog_of_verticalStrands {T : FramedParenthesizedTangleB m 0} {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hp : StrictMono p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (hT : T.toTangleB = verticalStrands w h hw hh p hp.injective hpw)
    (hf : ∀ i, T.framingNumber i = 0) (hb : T.topParen = T.botParen) :
    stringLinkIntegralLog hΦ hG T = 0 := by
  have hD := isStringLinkDiagram_verticalStrands (length_unsigned_topParen hb) hw hh hp hpw
  rw [← hT] at hD
  rw [stringLinkIntegralLog_eq hΦ hG (hD.isDiagramOf (by simpa using hf) rfl (congrArg _ hb.symm)),
    diagramIntegral_straight, GradedCompletion.log_one]

/-- **The full twist.** The logarithm of two strands with the diagram of a full twist is the chord
between them, with the sign of the crossings. -/
theorem stringLinkIntegralLog_of_presents_fullTwist {T : FramedParenthesizedTangleB 2 0} {q : Bool}
    (hD : (fullTwist q).Presents (Equiv.sumEmpty (Fin 2) (Fin 0)).symm T.toFramedTangleB) :
    stringLinkIntegralLog hΦ hG T = (if q then 1 else -1 : ℤ) • chordSeries K := by
  have h {u v : NonAssocWord Bool} (h : boundarySigns u = Level.signList v)
      (hu : Level.unsigned u = .of () * .of ()) : Level.unsigned u = Level.unsigned v := by
    rw [hu, eq_comm, ← NonAssocWord.length_eq_two_iff, ← QTangleDecomposition.length_signList, ← h,
      boundarySigns, List.length_map, QTangleDecomposition.length_signList, hu]
    rfl
  have hw := hD.boundarySigns_eq
  rw [stringLinkIntegralLog_eq hΦ hG ⟨hD, h (hw.1.trans T.toList_topParen.symm) rfl,
    h (hw.2.trans T.toList_botParen.symm) rfl⟩, diagramIntegral_fullTwist, GradedCompletion.log_exp]
  rw [map_zsmul, chordSeries, GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one,
    smul_zero]

end FurtherNotions.BracketedIntegral
