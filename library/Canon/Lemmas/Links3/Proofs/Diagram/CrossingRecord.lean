/-
Two definitions of the record of a crossing agree.
-/
import Canon.Lemmas.Braid.PlatRecordCode
import Canon.Published3.Diagram.CrossingRecord

/-!
# The record of a crossing

`Braid.PlatRecord.recordOf` writes the record of a crossing of the plat closure of a braid word,
from the labels at its four ends, the sign of its letter and the directions of its two strands. It
is the official record `Published3.crossingRecord`.

* `Published3.Links.CrossingRecord.recordOf_eq`: for a crossing of any oriented diagram.
* `Published3.Links.CrossingRecord.recordOf_platClosure`: for a crossing of a plat closure.
-/

namespace Published3.Links.CrossingRecord

open Braid Diagram

/-- **The records agree.** The record written from the labels at the four ends of a crossing is the
official record of the crossing. Here the letter is positive when the strand through the ends `1`
and `3` is the upper one, and the strands through the ends `0` and `1` point down when the one
leaves the crossing there and the other arrives there. -/
theorem recordOf_eq (D : PD) (o : D.Orientation) (ℓ : D.Edge → ℕ) (c : D.Crossing) :
    PlatRecord.recordOf [ℓ (D.edgeOf (c, 0)), ℓ (D.edgeOf (c, 1)), ℓ (D.edgeOf (c, 2)),
      ℓ (D.edgeOf (c, 3))] (D.oddOver c) (o.out (c, 0)) (!o.out (c, 1)) =
      crossingRecord D o ℓ c := by
  obtain ⟨u, hu, hval⟩ : ∃ u : ZMod 4, D.underIn o c = (c, u) ∧
      u.val = PlatRecord.underEnd (D.oddOver c) (o.out (c, 0)) (!o.out (c, 1)) := by
    rw [PD.underIn]
    cases D.oddOver c <;> simp only [Bool.false_eq_true, if_true, if_false]
    · cases o.out (c, 1)
      exacts [⟨1, rfl, rfl⟩, ⟨3, rfl, rfl⟩]
    · cases o.out (c, 0)
      exacts [⟨0, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
  have hs : (if D.sign o c = 1 then 1 else 0) =
      bif (o.out (c, 0) == !!o.out (c, 1)) != D.oddOver c then 1 else 0 := by
    rw [PD.sign]
    cases D.oddOver c <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl
  rw [PlatRecord.recordOf, ← hval,
    ← PlatRecord.drop_append_take_ends (fun k => ℓ (D.edgeOf (c, k))) u, ← hs, crossingRecord, hu]
  rfl

/-- **The records of a plat closure agree.** For a braid word whose strands come back to their
positions, the record written from the letter of a crossing and from the directions of the strands
above it is the official record of this crossing of the plat closure. -/
theorem recordOf_platClosure {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : platPerm (w.map fun x => x.1.val) = 1) (ℓ : (platClosure n w).Edge → ℕ)
    (c : Fin w.length) :
    PlatRecord.recordOf [ℓ ((platClosure n w).edgeOf (c, 0)), ℓ ((platClosure n w).edgeOf (c, 1)),
      ℓ ((platClosure n w).edgeOf (c, 2)), ℓ ((platClosure n w).edgeOf (c, 3))] (w.get c).2
      (platDown (w.map fun x => x.1.val) c.val (w.get c).1.val)
      (platDown (w.map fun x => x.1.val) c.val ((w.get c).1.val + 1)) =
      crossingRecord (platClosure n w) (platOrientation w h) ℓ c := by
  have hodd : (platClosure n w).oddOver c = (w.get c).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = _
    cases (w.get c).2 <;> rfl
  have h₁ := congrArg (!·) (platOrientation_out_one w h c)
  refine Eq.trans ?_ (recordOf_eq (platClosure n w) (platOrientation w h) ℓ c)
  exact congr (congr (congrArg (PlatRecord.recordOf _) hodd.symm)
    (platOrientation_out_zero w h c).symm) (h₁.trans (Bool.not_not _)).symm

end Published3.Links.CrossingRecord
