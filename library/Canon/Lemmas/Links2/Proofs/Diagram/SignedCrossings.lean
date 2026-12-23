import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.JonesCounting.TableCounts
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode

/-!
# Numbers of positive and of negative crossings

The numbers of positive and of negative crossings of an oriented tangle diagram
(`BarNatan.OrientedTangleDiagram.numPositive`, `numNegative`) are compared with two notions of the
proofs: the numbers of signed crossings of a code `Canon.LinkDiagram`, and the numbers read from the
word of a diagram by `JonesCounting.positiveCount` and `JonesCounting.negativeCount`. A link diagram
is a tangle diagram without ends.

## Main results

* `exists_tangleCode_eq_iff`: the codes of the oriented tangle diagrams without ends are the planar
  codes.
* `numNegative_tangleCode`, `numPositive_tangleCode`: the numbers of crossings of each sign agree.
* `negativeCount_eq`, `positiveCount_eq`: so do the numbers read from the word of a diagram.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD BarNatan JonesCounting

variable {D : Canon.LinkDiagram} (T : OrientedTangleDiagram [])

/-- The code with fixed slots of the oriented link diagram drawn by an oriented tangle diagram
without ends. -/
def tangleCode : Canon.LinkDiagram := T.toCode.1.toLinkDiagram T.toCode.2

/-- The codes of the oriented tangle diagrams without ends are the planar ones. -/
theorem exists_tangleCode_eq_iff : (∃ T, tangleCode T = D) ↔ D.IsPlanar := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨T, rfl⟩
    exact toLinkDiagram_isPlanar _ _
  · obtain ⟨T, hT⟩ := OrientedTangleDiagram.exists_toCode_eq _ (ofLinkOrientation D h)
    refine ⟨T, ?_⟩
    rw [tangleCode, hT]
    exact Published3.Links.toLinkDiagram_ofUnoriented _ h

/-- The positive crossings of an oriented labelled code are those of the code read from it. -/
theorem card_sign_eq_one (P : PD) (o : P.Orientation) :
    (Finset.univ.filter fun c => P.sign o c = 1).card = (P.toLinkDiagram o).numPositive := by
  have h : ∀ c, P.sign o c = 1 ↔ P.isPositiveAt o c = true := fun c => by
    rw [sign_eq_ite_isPositiveAt]
    cases P.isPositiveAt o c <;> simp
  exact (Finset.card_filter _ _).trans ((Finset.sum_congr rfl fun c _ =>
    if_congr (h c) rfl rfl).trans (Finset.card_filter _ _).symm)

/-- The negative crossings of an oriented labelled code are those of the code read from it. -/
theorem card_sign_eq_neg_one (P : PD) (o : P.Orientation) :
    (Finset.univ.filter fun c => P.sign o c = -1).card = (P.toLinkDiagram o).numNegative := by
  have h : ∀ c, P.sign o c = -1 ↔ P.isPositiveAt o c = false := fun c => by
    rw [sign_eq_ite_isPositiveAt]
    cases P.isPositiveAt o c <;> simp
  exact (Finset.card_filter _ _).trans ((Finset.sum_congr rfl fun c _ =>
    if_congr (h c) rfl rfl).trans (Finset.card_filter _ _).symm)

/-- **Numbers of positive crossings agree.** -/
theorem numPositive_tangleCode : (tangleCode T).numPositive = T.numPositive :=
  (card_sign_eq_one _ _).symm.trans T.numPositive_toPD

/-- **Numbers of negative crossings agree.** -/
theorem numNegative_tangleCode : (tangleCode T).numNegative = T.numNegative :=
  (card_sign_eq_neg_one _ _).symm.trans T.numNegative_toPD

variable {T} {P : PD} {o : P.Orientation} {p : List ℕ × List Bool}

/-- Isomorphic codes have as many positive and as many negative crossings. -/
theorem card_eq_of_isIso {D' : Canon.LinkDiagram} (h : D.IsIso D') :
    D.numPositive = D'.numPositive ∧ D.numNegative = D'.numNegative := by
  obtain ⟨-, e, he, -⟩ := h
  refine ⟨Finset.card_equiv e fun c => ?_, Finset.card_equiv e fun c => ?_⟩ <;> simp [he]

/-- **The number of positive crossings read from a word** is that of every tangle diagram without
ends that draws the oriented diagram written down in the word. -/
theorem positiveCount_eq (hp : IsRecordOf P o p) (h : (P.toLinkDiagram o).IsIso (tangleCode T)) :
    positiveCount p = T.numPositive := by
  rw [hp.positiveCount_eq, card_sign_eq_one, (card_eq_of_isIso h).1, numPositive_tangleCode]

/-- **The number of negative crossings read from a word** is that of every tangle diagram without
ends that draws the oriented diagram written down in the word. -/
theorem negativeCount_eq (hp : IsRecordOf P o p) (h : (P.toLinkDiagram o).IsIso (tangleCode T)) :
    negativeCount p = T.numNegative := by
  rw [hp.negativeCount_eq, card_sign_eq_neg_one, (card_eq_of_isIso h).2, numNegative_tangleCode]

end Published2.Links.Diagram
