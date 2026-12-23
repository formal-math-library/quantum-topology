/-
Juxtaposition of framed points is associative up to isotopy.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Families

/-!
# Juxtaposition of framed points up to isotopy

## Main results

* `FurtherTheorems.FramedPoints.isIsotopic_beside_assoc`: juxtaposition is associative up to isotopy.
* `FurtherTheorems.FramedPoints.isIsotopic_beside_beside`: juxtapositions in two directions can be
  exchanged.
* `FurtherTheorems.FramedPoints.isIsotopic_mirror_beside`: reflection exchanges the two factors.
-/

open Set

namespace FurtherTheorems.FramedPoints

variable {k : ℕ} (i j : Fin (k + 1)) (S T U V : FramedPoints k)

/-- Juxtaposition is associative up to isotopy. -/
theorem isIsotopic_beside_assoc :
    ((S.beside i T).beside i U).IsIsotopic (S.beside i (T.beside i U)) := by
  have h : ∀ (S : FramedPoints k) (x : S.carrier), 0 < x.1 i ∧ x.1 i < 1 := fun S x =>
    S.mem_Ioo x x.2 i
  refine (((isFamily_self S).beside i (isFamily_self T)).beside i
    (isFamily_self U)).isIsotopic_slide (((isFamily_self S).beside i
      ((isFamily_self T).beside i (isFamily_self U))).comp_equiv (Equiv.sumAssoc _ _ _))
    (by rintro ((a | a) | a) <;> rfl) i ?_ ?_
  · rintro ((a | a) | a) j hj <;> simp [mapCoord_of_ne hj]
  · rintro ((a | a) | a) ((b | b) | b) - hab <;>
    · have ha := h _ a
      have hb := h _ b
      simp at hab ⊢
      linarith

/-- Two juxtapositions in different directions can be exchanged. -/
theorem isIsotopic_beside_beside (hij : i ≠ j) :
    ((S.beside i T).beside j (U.beside i V)).IsIsotopic
      ((S.beside j U).beside i (T.beside j V)) := by
  refine (((isFamily_self S).beside i (isFamily_self T)).beside j
    ((isFamily_self U).beside i (isFamily_self V))).isIsotopic_of_eq
    ((((isFamily_self S).beside j (isFamily_self U)).beside i
      ((isFamily_self T).beside j (isFamily_self V))).comp_equiv (Equiv.sumSumSumComm _ _ _ _))
    ?_ ?_
  · rintro ((a | a) | (a | a)) <;> simp [mapCoord_comm hij]
  · rintro ((a | a) | (a | a)) <;> rfl

/-- The framed `0`-tangle without points is a left unit up to isotopy. -/
theorem isIsotopic_empty_beside : ((empty k).beside i S).IsIsotopic S := by
  refine (((isFamily_empty k).beside i (isFamily_self S)).comp_equiv
    (Equiv.emptySum Empty _).symm).isIsotopic_slide (isFamily_self S) (fun _ => rfl) i
    (fun a j hj => ?_) fun a b _ h => ?_
  · simp [mapCoord_of_ne hj]
  · simp at h
    linarith

/-- The framed `0`-tangle without points is a right unit up to isotopy. -/
theorem isIsotopic_beside_empty : (S.beside i (empty k)).IsIsotopic S := by
  refine (((isFamily_self S).beside i (isFamily_empty k)).comp_equiv
    (Equiv.sumEmpty _ Empty).symm).isIsotopic_slide (isFamily_self S) (fun _ => rfl) i
    (fun a j hj => ?_) fun a b _ h => ?_
  · simp [mapCoord_of_ne hj]
  · simp at h
    linarith

/-- Two reflections cancel. -/
theorem isIsotopic_mirror_mirror : ((S.mirror i).mirror i).IsIsotopic S := by
  refine (((isFamily_self S).mirror i).mirror i).isIsotopic_of_eq (isFamily_self S) (fun a => ?_)
    fun a => ?_
  · simp [mapCoord]
  · exact funext fun j => coordReflection_coordReflection i _

/-- Reflection exchanges the two factors of a juxtaposition. -/
theorem isIsotopic_mirror_beside :
    ((S.beside i T).mirror i).IsIsotopic ((T.mirror i).beside i (S.mirror i)) := by
  refine (((isFamily_self S).beside i (isFamily_self T)).mirror i).isIsotopic_of_eq
    ((((isFamily_self T).mirror i).beside i ((isFamily_self S).mirror i)).comp_equiv
      (Equiv.sumComm _ _)) ?_ ?_
  · rintro (a | a) <;>
    · simp only [mapCoord_mapCoord, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
      congr 1
      funext t
      simp only [Function.comp_apply]
      ring
  · rintro (a | a) <;> rfl

end FurtherTheorems.FramedPoints
