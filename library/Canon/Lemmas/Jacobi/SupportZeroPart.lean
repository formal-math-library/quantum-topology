import Canon.Lemmas.Jacobi.SupportReverse

/-!
# The part of a class of chord diagrams without univalent vertices on a component

The relations AS, IHX and STU and the identification of diagrams do not change whether a chord
diagram has a univalent vertex on a given component of the support, so that keeping the diagrams
without univalent vertices on the component, and sending the others to zero, is a linear map of
the space of chord diagrams.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The part without univalent vertices on the component `o`: the linear map of the space of
chord diagrams that keeps the class of a diagram without univalent vertices on `o` and sends the
class of every other diagram to zero. -/
def zeroPart (o : X) : SupportSpace k closed →ₗ[k] SupportSpace k closed :=
  lift (fun D => if D.legs o = [] then of k closed D else 0)
    (fun D E h => by
      have hE : E.legs o = [] ↔ D.legs o = [] := by
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, length_legs_eq_of_iso h o]
      by_cases hD : D.legs o = []
      · rw [if_pos hD, if_pos (hE.mpr hD), of_iso h]
      · rw [if_neg hD, if_neg fun h' => hD (hE.mp h')])
    (fun D v i j hij => by
      change (if D.legs o = [] then of k closed (D.swapSlots v i j) else 0) = _
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hvw hD => by
      change _ = (if D.legs o = [] then of k closed (D.ihxH v w) else 0)
        - (if D.legs o = [] then of k closed (D.ihxX v w) else 0)
      split_ifs
      · exact of_ihx D hvw hD
      · exact (sub_zero 0).symm)
    (fun D x l₁ l₂ p q hpq hl => by
      have hU : (D.permLegs (Equiv.swap p q)).legs o = [] ↔ D.legs o = [] :=
        List.map_eq_nil_iff
      have hS : (D.fuse p q hpq).legs o = [] ↔ D.legs o = [] := by
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
        by_cases hox : o = x
        · have h1 := D.length_legs_fuse_self hpq hl
          have h2 : (D.legs x).length = l₁.length + (l₂.length + 1 + 1) := by
            rw [hl, List.length_append, List.length_cons, List.length_cons]
          rw [hox]
          omega
        · rw [D.length_legs_fuse_of_ne hpq hl hox]
      by_cases hD : D.legs o = []
      · rw [if_pos (hS.mpr hD), if_pos hD, if_pos (hU.mpr hD), of_stu D hpq hl]
      · rw [if_neg fun h' => hD (hS.mp h'), if_neg hD, if_neg fun h' => hD (hU.mp h'), sub_zero])

theorem zeroPart_of (o : X) (D : ListedDiagram X) :
    zeroPart o (of k closed D) = if D.legs o = [] then of k closed D else 0 :=
  lift_of _ _ _ _ _ D

end SupportSpace

end Jacobi
