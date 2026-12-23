/-
Duals of summands of objects of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms

/-!
# Duals of summands

An object that is a retract of an object with a dual has a dual, if the idempotent is a retract of
the identity and its mate splits.

* `ArrowClasses.IsDual.retract`: dual pairs of retracts.
* `exists_isDualPair_of_retract`: existence.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}
  {x P : D.hom i j} {y Q : D.hom j i}

namespace ArrowClasses

/-- Retracts of the objects of a dual pair are a dual pair if their idempotents correspond. -/
theorem IsDual.retract {ev : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
    (h : IsDual ev coev) {l : P ⟶ x} {r : x ⟶ P} (hP : cls l * cls r = 1) {l' : Q ⟶ y} {r' : y ⟶ Q}
    (hQ : cls l' * cls r' = 1) (H : tensorRight D x (cls r' * cls l') * cls ev =
      tensorLeft D y (cls r * cls l) * cls ev) :
    IsDual (((D.right P).map _ _).obj l' ≫ ((D.left y).map _ _).obj l ≫ ev)
      ((coev ≫ ((D.right y).map _ _).obj r) ≫ ((D.left P).map _ _).obj r') := by
  let e := ((D.left y).map _ _).obj l ≫ ev
  let c := coev ≫ ((D.right y).map _ _).obj r
  have he : cls e = tensorLeft D y (cls l) * cls ev := cls_comp _ _
  have hc : cls c = cls coev * tensorRight D y (cls r) := cls_comp _ _
  have h₁ := interchange D (r' ≫ l') l
  have h₂ := interchange D r e
  have h₃ := interchange D coev l
  have h₄ := interchange D l' (((D.left P).map _ _).obj r')
  have h₅ := interchange D l' c
  have h₆ := interchange D e r'
  have h₇ := interchange D (r' ≫ l') coev
  simp only [cls_comp, ← map_cls, tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit,
    tensorRight_unit] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  constructor
  · calc
      _ = tensorRight D P (cls c) * tensorLeft D P (tensorRight D P (cls r' * cls l') * cls e) := by
        simp only [cls_comp, ← map_cls, map_mul, tensorLeft_tensorRight, mul_assoc, c, e]
      _ = tensorRight D P (cls c) * tensorLeft D P (cls e) := by
        rw [he, ← mul_assoc (tensorRight D P _), h₁, mul_assoc, H, ← mul_assoc, ← map_mul,
          ← mul_assoc, hP, one_mul]
      _ = tensorRight D P (cls coev) * (tensorLeft D x (cls e) * cls r) := by
        rw [hc, map_mul, mul_assoc, h₂]
      _ = cls l * (tensorRight D x (cls coev) * tensorLeft D x (cls ev)) * cls r := by
        rw [he, map_mul]
        simp only [← mul_assoc]
        rw [h₃]
      _ = 1 := by rw [h.1, mul_one, hP]
  · calc
      _ = tensorLeft D Q (cls c) * (tensorLeft D Q (tensorLeft D P (cls r')) *
          tensorRight D Q (tensorRight D P (cls l'))) * tensorRight D Q (cls e) := by
        simp only [cls_comp, ← map_cls, map_mul, mul_assoc, c, e]
      _ = cls l' * tensorLeft D y (cls c) * (tensorLeft D y (tensorLeft D P (cls r')) *
          tensorRight D Q (cls e)) := by
        rw [← h₄, h₅]
        simp only [mul_assoc]
      _ = cls l' * (tensorLeft D y (cls c) * tensorRight D y (cls e)) * cls r' := by
        rw [← h₆]
        simp only [mul_assoc]
      _ = cls l' * (tensorLeft D y (cls coev) * tensorRight D y (tensorRight D x (cls r' * cls l') *
          cls ev)) * cls r' := by
        rw [H, he, hc]
        simp only [map_mul, tensorLeft_tensorRight, mul_assoc]
      _ = cls l' * (cls r' * cls l' * (tensorLeft D y (cls coev) * tensorRight D y (cls ev))) *
          cls r' := by
        rw [map_mul, ← mul_assoc (tensorLeft D y _), ← h₇, mul_assoc (cls r' * cls l')]
      _ = 1 := by rw [h.2, mul_one, ← mul_assoc, hQ, one_mul, hQ]

end ArrowClasses

namespace GrayCategories

open ArrowClasses CoherentSections

/-- A retract of an object with a dual has a dual, if the idempotent is a retract of the identity
and the retracts of the identity of the dual split. -/
theorem exists_isDualPair_of_retract (h : D.IsDualPair x y) {l : P ⟶ x} {r : x ⟶ P}
    (hP : Nonempty (l ≫ r ≅ 𝟙 P)) (t : Retract (r ≫ l) (𝟙 x))
    (hy : ∀ f : y ⟶ y, Nonempty (Retract f (𝟙 y)) → ∃ (Q : D.hom j i) (l' : Q ⟶ y) (r' : y ⟶ Q),
      Nonempty (l' ≫ r' ≅ 𝟙 Q) ∧ Nonempty (r' ≫ l' ≅ f)) : ∃ Q, D.IsDualPair P Q := by
  obtain ⟨ev, coev, h⟩ := isDualPair_iff.1 h
  let F := toPairing ev y
  have hF : F.IsEquivalence := isEquivalence_toPairing y h
  let g := ((D.left y).map _ _).obj (r ≫ l) ≫ ev
  let s : Retract g (F.obj (𝟙 y)) := (t.map ((D.left y).map x x ⋙ postcomp _ ev)).trans
    (Retract.ofIso (eqToIso (congrArg (· ≫ ev)
      (((D.left y).map_id x).trans ((D.right x).map_id y).symm))))
  let e := F.objObjPreimageIso g
  obtain ⟨Q, l', r', hQ, hf⟩ := hy (F.objPreimage g) ⟨⟨F.preimage (e.hom ≫ s.i),
    F.preimage (s.r ≫ e.inv), F.map_injective (by simp)⟩⟩
  rw [← cls_eq_iff, cls_comp, cls_id] at hP hQ
  rw [← cls_eq_iff, cls_comp] at hf
  refine ⟨Q, isDualPair_iff.2 ⟨_, _, h.retract hP hQ ?_⟩⟩
  rw [hf, ← cls_comp r l]
  exact (cls_comp _ _).symm.trans ((cls_eq_iff.2 ⟨e⟩).trans (cls_comp _ _))

/-- Dual pairs of the opposite linear Gray category. -/
theorem isDualPair_reverse_iff :
    (reverse D).IsDualPair (i := i) (j := j) y x ↔ D.IsDualPair x y :=
  (isDualPair_iff (D := reverse D)).trans (Iff.trans ⟨fun ⟨e, c, h⟩ => ⟨e, c, h.2, h.1⟩,
    fun ⟨e, c, h⟩ => ⟨e, c, h.2, h.1⟩⟩ isDualPair_iff.symm)

end GrayCategories

end FurtherProofs
