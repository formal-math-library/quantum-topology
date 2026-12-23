import Canon.Lemmas.FiniteTypeFoundations.QTangle.ArcWrithe
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BracketedEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.NumberedIsotopy
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing
import Canon.Lemmas.Kontsevich.Bracketed.DiagramIntegral
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Lemmas.Tangle.FramedStrings
import Canon.Tangle.StringLink

/-!
# Diagrams of string links with bracketed ends

Every string link has a diagram with given brackets on its ends and given framing numbers. The
diagram presents every framed string link with these numbers, and its integral depends on these data
and on the isotopy class only.

## Main results

* `FurtherNotions.BracketedIntegral.exists_isStringLinkDiagram`: diagrams exist.
* `FurtherNotions.BracketedIntegral.IsStringLinkDiagram.presents`: they present framed string links.
* `FurtherNotions.BracketedIntegral.diagramIntegral_eq_of_unsigned_eq`,
  `FurtherNotions.BracketedIntegral.IsStringLinkDiagram.diagramIntegral_eq`: the integral is an
  invariant.
-/

open FiniteTypeFoundations TangleB
open Kontsevich (Level)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0} {b : NonAssocWord Unit} {w : Fin m → ℤ}

/-- A tangle whose projection is generic carries the blackboard framing. -/
theorem exists_toTangleB_eq_isBlackboard {a c : ℕ} {T : TangleB a c} (h : T.HasGenericProjection) :
    ∃ L : FramedTangleB a c, L.toTangleB = T ∧ L.IsBlackboard := by
  have key : ∀ {v : ℝ × ℝ × ℝ}, proj v ≠ 0 → v.1 ≠ 0 ∨ v.2.2 ≠ 0 := fun {v} hv => by
    by_contra hc
    push Not at hc
    exact hv (Prod.ext hc.1 hc.2)
  exact ⟨.blackboard T (fun i t ht => key (h.1 _ (Or.inl ⟨i, t, ht, rfl⟩)))
    (fun j t => key (h.1 _ (Or.inr ⟨j, t, rfl⟩))), rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Every string link is isotopic, with fixed ends, to a string link over the same points that
carries a framing with given framing numbers. -/
theorem exists_framed_isStringLink (hT : T.IsStringLink p) (w : Fin m → ℤ) :
    ∃ L : FramedTangleB m 0, L.toTangleB.IsStringLink p ∧ T.FixedEndIsotopic L.toTangleB ∧
      ∀ i, L.framingNumber i = w i := by
  obtain ⟨S, hTS, hS, hv, -⟩ := exists_fixedEndIsotopic_straight_of_descending hT.2
  obtain ⟨U, hSU, hU, -⟩ := exists_fixedEndIsotopic_isMorseAt S (hS.hasVerticalEnds hv)
  have hTU := hTS.trans hSU
  obtain ⟨hw, hh, e, he⟩ := exists_perm_of_fixedEndIsotopic hTU
  obtain ⟨B, rfl, -⟩ := exists_toTangleB_eq_isBlackboard hU.generic
  obtain ⟨L, hL, -, hLw⟩ := (renumbered B e 1).exists_framingNumber_eq w
  refine ⟨L, ?_, ?_, hLw⟩
  · rw [hL]
    refine ⟨hw.trans hT.1, fun i => ⟨(he i).1.trans ((hT.2 i).1.trans ?_),
      (he i).2.trans (hT.2 i).2⟩⟩
    show (p i, 0, T.height) = (p i, 0, B.height)
    rw [hh]
  · rw [hL]
    refine hTU.trans (IsReparam.fixedEndIsotopic ⟨e.symm, 1, fun _ t => t, fun _ t => t,
      IsReparamVia.of_forall rfl rfl (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩)
        fun j => j.elim0⟩)
    simp [renumbered]

/-- The signs on the two faces of a string link have a letter for every string. -/
theorem length_faceWord_of_isStringLink (hT : T.IsStringLink p) (top : Bool) :
    (T.faceWord top).length = m := by
  classical
  have hend : ∀ i c, T.IsTopEnd (i, c) ↔ c = false := fun i c => by
    cases c
    · simp [IsTopEnd, TangleB.endPoint, (hT.2 i).1]
    · simp [IsTopEnd, TangleB.endPoint, (hT.2 i).2, T.height_pos.ne]
  rw [length_faceWord]
  refine (congrArg Finset.card (?_ : _ = Finset.univ.image fun i => (i, !top))).trans ?_
  · ext ⟨i, c⟩
    cases c <;> cases top <;> simp [hend]
  · rw [Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h, Finset.card_univ,
      Fintype.card_fin]

/-- **Every string link has a diagram** with any brackets on its ends and any framing numbers. -/
theorem exists_isStringLinkDiagram (hT : T.IsStringLink p) (hb : b.length = m) (w : Fin m → ℤ) :
    ∃ D, IsStringLinkDiagram b T w D := by
  obtain ⟨L, hL, hTL, hLw⟩ := exists_framed_isStringLink hT w
  obtain ⟨S, W, hS, hW, hends, hSL⟩ := exists_isMorseWord_endPoint_eq L
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  have hlen : ∀ top, (S.faceWord top).length = b.length := fun top => by
    refine (congrArg _ ?_).trans ((length_faceWord_of_isStringLink hL top).trans hb.symm)
    cases top
    · exact hSL.toTangleB.botWord_eq
    · exact hSL.toTangleB.topWord_eq
  have hc : ∀ top, boundarySigns (f b ((S.faceWord top).map not)) = S.faceWord top := fun top => by
    rw [boundarySigns, (hf _ _ (by rw [List.length_map, hlen])).2]
    simp [Function.comp_def]
  obtain ⟨ls, z, hC⟩ := DrawnTangle.exists_isCut hW _ _ (hc true) (hc false)
  obtain ⟨D, -, hDt, hDb, hD⟩ := hC.exists_draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm
  have h0 : ∀ i, S.arc i 0 = L.arc i 0 := fun i => hends (i, false)
  refine ⟨D, ?_, ?_, fun i => ?_, S.toTangleB, hTL.trans hSL.toTangleB.symm, fun i => ?_, hD⟩
  · rw [hDt]
    exact (hf _ _ (by rw [List.length_map, hlen])).1
  · rw [hDb]
    exact (hf _ _ (by rw [List.length_map, hlen])).1
  · have h := hD.framingNumber_eq_writhe hS i
    rw [hSL.framingNumber_eq_of_arc_zero_eq (h0 i), hLw] at h
    exact_mod_cast h.symm
  · rw [h0, (hL.2 i).1, (hT.2 i).1, hTL.height_eq]

/-- **A picture of a framed string link presents it** if the signs of the crossings of every string
with itself add up to its framing number. -/
theorem presents_of_draws {L : FramedTangleB m 0} {D : QTangleDecomposition (Fin m)}
    (hL : ∀ i, L.framingNumber i = D.writhe i i) {S : TangleB m 0}
    (hLS : L.toTangleB.FixedEndIsotopic S) (h0 : ∀ i, S.arc i 0 = L.arc i 0)
    (hS : D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm S) :
    D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L := by
  obtain ⟨z, hC⟩ := hS.exists_isCut
  obtain ⟨S, rfl, hbb⟩ := exists_toTangleB_eq_isBlackboard hC.isMorseWord.1.hasGenericProjection
  refine ⟨S, S, hbb, hS, .refl S, exists_numbered_of_fixedEndIsotopic
    (FramedTangleB.fixedEndIsotopic_of_toTangleB hLS.symm fun i j hij => ?_) h0⟩
  obtain rfl : i = j := (L.arc_injective i j 0 (by simp) 0 (by simp) ((h0 i).symm.trans hij)).1
  exact (hS.framingNumber_eq_writhe hbb _).trans (hL _).symm

/-- **A diagram of a framed string link presents it.** -/
theorem IsStringLinkDiagram.presents {L : FramedTangleB m 0} (hL : ∀ i, L.framingNumber i = w i)
    {D : QTangleDecomposition (Fin m)} (hD : IsStringLinkDiagram b L.toTangleB w D) :
    D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L := by
  obtain ⟨-, -, hw, S, hLS, h0, hS⟩ := hD
  exact presents_of_draws (fun i => by rw [hL, hw]) hLS h0 hS

/-- **Diagrams that present one framed tangle** and have the same brackets at the top and at the
bottom have the same integral. -/
theorem diagramIntegral_eq_of_unsigned_eq {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : StrandChord.CompletedChordAlgebra K (Fin 3)} (hΦ : StrandChord.IsAssociator K Φ)
    (hG : StrandChord.IsGroupLike Φ) {L : FramedTangleB m 0} {D D' : QTangleDecomposition (Fin m)}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L)
    (hD' : D'.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L)
    (ht : Level.unsigned D.top = Level.unsigned D'.top)
    (hb : Level.unsigned D.bottom = Level.unsigned D'.bottom) :
    diagramIntegral Φ D = diagramIntegral Φ D' := by
  have key := hD.withNu_eq_of_unsigned hΦ hG hD' ht hb
  obtain ⟨T, T₁, -, hT, -⟩ := hD
  rw [show D.closed = fun _ => false from funext fun x => hT.1 x] at key
  exact Subtype.ext (congrArg (fun Z : GradedCompletion.space _ => PowerSeries.mk Z.1) key)

/-- **Diagrams that present a framed string link** and have the same brackets at the top and at the
bottom have the integral of the diagrams of the string link. -/
theorem diagramIntegral_eq_of_presents {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : StrandChord.CompletedChordAlgebra K (Fin 3)} (hΦ : StrandChord.IsAssociator K Φ)
    (hG : StrandChord.IsGroupLike Φ) {L : FramedTangleB m 0}
    (hL : ∀ i, L.framingNumber i = w i) {D D' : QTangleDecomposition (Fin m)}
    (hD : IsStringLinkDiagram b L.toTangleB w D)
    (hD' : D'.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L)
    (ht : Level.unsigned D'.top = b) (hb : Level.unsigned D'.bottom = b) :
    diagramIntegral Φ D' = diagramIntegral Φ D :=
  diagramIntegral_eq_of_unsigned_eq hΦ hG hD' (hD.presents hL) (ht.trans hD.1.symm)
    (hb.trans hD.2.1.symm)

/-- **The integral does not depend on the diagram.** -/
theorem IsStringLinkDiagram.diagramIntegral_eq {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : StrandChord.CompletedChordAlgebra K (Fin 3)} (hΦ : StrandChord.IsAssociator K Φ)
    (hG : StrandChord.IsGroupLike Φ) {D D' : QTangleDecomposition (Fin m)}
    (hD : IsStringLinkDiagram b T w D) (hD' : IsStringLinkDiagram b T w D') :
    diagramIntegral Φ D = diagramIntegral Φ D' := by
  obtain ⟨ht, hb, hw, S, hTS, h0, hS⟩ := hD
  obtain ⟨ht', hb', hw', S', hTS', h0', hS'⟩ := hD'
  obtain ⟨z, hC⟩ := hS'.exists_isCut
  obtain ⟨L, rfl, hL⟩ := exists_toTangleB_eq_isBlackboard hC.isMorseWord.1.hasGenericProjection
  have hLw : ∀ i, L.framingNumber i = w i := fun i =>
    (hS'.framingNumber_eq_writhe hL i).trans (congrArg _ (hw' i))
  exact diagramIntegral_eq_of_presents hΦ hG hLw ⟨ht', hb', hw', _, .refl _, fun _ => rfl, hS'⟩
    (IsStringLinkDiagram.presents hLw
      ⟨ht, hb, hw, S, hTS'.symm.trans hTS, fun i => (h0 i).trans (h0' i).symm, hS⟩) ht hb

end FurtherNotions.BracketedIntegral
