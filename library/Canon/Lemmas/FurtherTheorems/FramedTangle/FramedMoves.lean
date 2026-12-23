/-
Framed Reidemeister moves keep the tangle and the writhe.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BaseMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleMoves
import Canon.Lemmas.BarNatan.TangleMove
import Canon.FurtherTheorems.FramedTangle.Moves

/-!
# Framed Reidemeister moves and the writhe

Diagrams of one framed tangle draw the same tangle and have the same writhe.
-/

open BarNatan BarNatan.OrientedTangleDiagram

namespace FurtherTheorems.FramedTangle

variable {s : List Bool} {T T' : OrientedTangleDiagram s}

/-- **A framed move** keeps the tangle and the writhe. -/
theorem FramedMove.mk_eq_and_writhe_eq (h : FramedMove T T') :
    OrientedTangle.mk T = OrientedTangle.mk T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative := by
  induction h with
  | @r1 a P Q h h' hp hn =>
    refine ⟨(Quot.sound (.inr h)).trans (Quot.sound (.inr h')), ?_⟩
    rw [hp, hn, sub_self]
    cases a <;> rfl
  | r2 a c =>
    obtain ⟨h1, h2, h3, h4⟩ := numPositive_bigon a c
    exact ⟨Quot.sound (.inr (.r2 a c)), by rw [h1, h2, h3, h4]; rfl⟩
  | r3 h a b c =>
    obtain ⟨h1, h2⟩ := numPositive_triangle h a b c
    exact ⟨Quot.sound (.inr (.r3 h a b c)), by rw [h1, h2]⟩
  | act D T T' i J ν hJ J' ν' hJ' _ hne ih =>
    refine ⟨OrientedTangle.mk_eq_of_isActOriented
      (OrientedPlanarArcCode.isActOriented_composite hJ ν)
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν') fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · exact hj ▸ ih.1
      · rw [hne j hj]
    · have h1 := numPositive_composite D T J ν hJ
      have h2 := numPositive_composite D T' J' ν' hJ'
      have h3 := sum_add_eq_sum_add (fun j => (T j).numPositive) (fun j => (T' j).numPositive) i
        fun j hj => by rw [hne j hj]
      have h4 := sum_add_eq_sum_add (fun j => (T j).numNegative) (fun j => (T' j).numNegative) i
        fun j hj => by rw [hne j hj]
      have h5 := ih.2
      omega

/-- **Diagrams of one framed tangle** draw the same tangle and have the same writhe. -/
theorem FramedReidemeisterEquivalent.mk_eq_and_writhe_eq
    (h : FramedReidemeisterEquivalent T T') :
    OrientedTangle.mk T = OrientedTangle.mk T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative := by
  induction h with
  | rel T T' h =>
    rcases h with h | h
    · have h1 := h.numNegative_eq
      have h2 := T.numPositive_add_numNegative
      have h3 := T'.numPositive_add_numNegative
      exact ⟨Quot.sound (.inl h), by omega⟩
    · exact h.mk_eq_and_writhe_eq
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

end FurtherTheorems.FramedTangle
