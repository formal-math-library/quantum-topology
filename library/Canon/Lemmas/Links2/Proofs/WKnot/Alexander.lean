import Canon.Lemmas.Links2.Proofs.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.WeightInvariance
import Canon.Other.Proofs.FiniteType.WKnot.Alexander
import Canon.WKnot.Expansion

/-!
# The Alexander polynomial and the self-linking number of a long w-knot diagram agree

Numbering the arrows of a Gauss diagram by the order of their tails keeps the places of their
ends, their signs and their directions. So the self-linking number, the matrix of spans and the
Alexander polynomial of a diagram of the proofs are those of its official diagram.

## Main results

* `Published2.Links.WKnot.selfLinking_toLong`
* `Published2.Links.WKnot.spanMatrix_toLong`
* `Published2.Links.WKnot.alexander_toLong`
-/

namespace Published2.Links.WKnot

open List
open Canon.FiniteType.WKnot (GaussDiagram ArrowEnd EndPoint)
open _root_.WKnot (LongGaussDiagram)

variable (D : GaussDiagram)

/-- The tails of the official diagram are the ranks of the tails, with the signs. -/
theorem tails_word_toLong : _root_.WKnot.tails (toLong D).word =
    (Canon.FiniteType.WKnot.tails D.ends).map fun a =>
      ((Canon.FiniteType.WKnot.tails D.ends).idxOf a, D.sign a) := by
  rw [toLong, LongGaussDiagram.word_ofWord_eq_map (valid_signedWord D), _root_.WKnot.tails_map]
  conv_lhs => enter [2]; rw [tails_signedWord]
  rw [map_map]
  exact map_congr_left fun a _ => by simp [idxOf_tails_signedWord]

/-- **The self-linking number of a diagram is that of its official diagram.** -/
theorem selfLinking_toLong : (toLong D).selfLinking = D.selfLinking := by
  rw [LongGaussDiagram.selfLinking, tails_word_toLong, map_map, GaussDiagram.selfLinking,
    GaussDiagram.arrows, sum_toFinset _ D.isArrowWord.nodup_tails]
  rfl

theorem crossings_toLong : (toLong D).crossings = D.arrows.card := by
  rw [LongGaussDiagram.crossings, tails_word_toLong, length_map, GaussDiagram.arrows,
    toFinset_card_of_nodup D.isArrowWord.nodup_tails]

/-- The arrows of a diagram are the crossings of its official diagram. -/
noncomputable def arrowsEquiv : D.arrows ≃ Fin (toLong D).crossings :=
  Equiv.ofBijective
    (fun a => ⟨(Canon.FiniteType.WKnot.tails D.ends).idxOf a.1, by
      rw [LongGaussDiagram.crossings, tails_word_toLong, length_map]
      exact idxOf_lt_length_iff.2 (mem_arrows.1 a.2)⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, ?_⟩
    · exact Subtype.ext ((idxOf_inj (mem_arrows.1 a.2)).1 (congrArg Fin.val h))
    · rw [Fintype.card_coe, Fintype.card_fin, crossings_toLong]

theorem val_arrowsEquiv (a : D.arrows) :
    (arrowsEquiv D a : ℕ) = (Canon.FiniteType.WKnot.tails D.ends).idxOf a.1 := rfl

/-- The sign of a crossing of the official diagram is that of the arrow. -/
theorem sign_arrowsEquiv (a : D.arrows) : (toLong D).sign (arrowsEquiv D a) = D.sign a := by
  refine (toLong D).sign_fst (a := ((Canon.FiniteType.WKnot.tails D.ends).idxOf a.1, D.sign a)) ?_
  rw [tails_word_toLong]
  exact mem_map_of_mem (mem_arrows.1 a.2)

/-- The end point of an arrow as a passage through a crossing of the official diagram. -/
def passage (e : EndPoint ℕ) : ℕ ⊕ ℕ :=
  match e.2 with
  | .tail => .inl ((Canon.FiniteType.WKnot.tails D.ends).idxOf e.1)
  | .head => .inr ((Canon.FiniteType.WKnot.tails D.ends).idxOf e.1)

theorem position_passage {e : EndPoint ℕ} (he : e ∈ D.ends) :
    (toLong D).position (passage D e) = D.ends.idxOf e := by
  have hw : (toLong D).word.map (Sum.map Prod.fst Prod.fst) = D.ends.map (passage D) := by
    rw [word_toLong, map_map]
    refine map_congr_left fun e _ => ?_
    rcases e with ⟨a, _ | _⟩ <;> rfl
  rw [LongGaussDiagram.position, hw]
  refine _root_.WKnot.idxOf_map_of_injOn fun e' he' h => ?_
  have hi : ∀ {e e' : EndPoint ℕ}, e ∈ D.ends → (Canon.FiniteType.WKnot.tails D.ends).idxOf e.1 =
      (Canon.FiniteType.WKnot.tails D.ends).idxOf e'.1 → e.1 = e'.1 := fun he h =>
    (idxOf_inj (D.isArrowWord.mem_tails_fst he)).1 h
  rcases e with ⟨a, _ | _⟩ <;> rcases e' with ⟨b, _ | _⟩ <;> simp only [passage, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h
  · exact Prod.ext (hi he h) rfl
  · exact Prod.ext (hi he h) rfl

theorem position_inl (a : D.arrows) :
    (toLong D).position (.inl (arrowsEquiv D a)) = D.place a .tail :=
  position_passage D (Canon.FiniteType.WKnot.mem_tails.1 (mem_arrows.1 a.2))

theorem position_inr (a : D.arrows) :
    (toLong D).position (.inr (arrowsEquiv D a)) = D.place a .head :=
  position_passage D ((D.isArrowWord.tail_mem_iff _).1
    (Canon.FiniteType.WKnot.mem_tails.1 (mem_arrows.1 a.2)))

/-- **The direction of an arrow is that of the crossing of the official diagram.** -/
theorem direction_arrowsEquiv (a : D.arrows) :
    (toLong D).direction (arrowsEquiv D a) = D.direction a := by
  rw [LongGaussDiagram.direction, position_inl, position_inr, GaussDiagram.direction]

/-- **The matrix of spans of a diagram is that of its official diagram.** -/
theorem spanMatrix_toLong :
    (toLong D).spanMatrix.submatrix (arrowsEquiv D) (arrowsEquiv D) = D.spanMatrix := by
  ext i j
  rw [Matrix.submatrix_apply, LongGaussDiagram.spanMatrix, Matrix.of_apply,
    GaussDiagram.spanMatrix]
  refine if_congr ?_ rfl rfl
  rw [LongGaussDiagram.InSpan, position_inl, position_inr, position_inr]
  omega

/-- **The Alexander polynomial of a diagram is that of its official diagram.** -/
theorem alexander_toLong : (toLong D).alexander = D.alexander := by
  rw [LongGaussDiagram.alexander, GaussDiagram.alexander,
    ← Matrix.det_submatrix_equiv_self (arrowsEquiv D)]
  congr 1
  simp only [Matrix.submatrix_add, Matrix.submatrix_sub, Pi.add_apply, Pi.sub_apply,
    Matrix.submatrix_one_equiv, ← Matrix.submatrix_mul_equiv _ _ _ (arrowsEquiv D),
    Matrix.submatrix_diagonal_equiv, ← spanMatrix_toLong, Matrix.submatrix_map]
  congr 4
  funext a
  simp [sign_arrowsEquiv, direction_arrowsEquiv]

end Published2.Links.WKnot
