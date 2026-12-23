/-
The walks between the undercrossing ends of a link diagram.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.FurtherTheory.FirstReturn

/-!
# Walks between undercrossing ends

Passing through the crossings is an involution of the undercrossing ends of a link diagram without
fixed points.  Such an involution and a walk round faces make a combinatorial map.

## Main definitions

* `FurtherTheory.mapOfWalk`: the map with given faces and given pairs of darts.
* `FurtherTheory.throughCrossing`: the involution.
-/

namespace FurtherTheory

open Diagram Equiv Equiv.Perm

/-- The cycles of an involution are pairs. -/
theorem sameCycle_iff_of_involutive {D : Type*} {f : Perm D} (hf : ∀ d, f (f d) = d) (d d' : D) :
    f.SameCycle d d' ↔ d' = d ∨ d' = f d := by
  refine ⟨fun ⟨k, hk⟩ => ?_, ?_⟩
  · have h2 : f ^ (2 : ℤ) = 1 := Equiv.ext fun x => by
      rw [zpow_two, mul_apply, hf, one_apply]
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · rw [zpow_mul, h2, one_zpow, one_apply] at hk
      exact Or.inl hk.symm
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk
      exact Or.inr hk.symm
  · rintro (rfl | rfl)
    · exact SameCycle.rfl
    · exact ⟨1, by simp⟩

/-- The combinatorial map whose faces are the cycles of `w` and whose edges are the pairs of the
involution `f`.  Its vertices are the cycles of `f * w`. -/
def mapOfWalk {D : Type*} [Finite D] (w f : Perm D) (hf : ∀ d, f (f d) = d) (hne : ∀ d, f d ≠ d) :
    CombinatorialMapB D (Quotient (SameCycle.setoid (f * w))) (Quotient (SameCycle.setoid f))
      (Quotient (SameCycle.setoid w)) where
  rot := f * w
  flip := f
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := hf
  flip_ne := hne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff d d' := Quotient.eq.trans (sameCycle_iff_of_involutive hf d d')
  face_eq_iff d d' := by
    rw [mul_inv_rev, inv_mul_cancel_right, sameCycle_inv]
    exact Quotient.eq

variable (P : PD)

/-- The two ends of a strand at a crossing lie both above or both below. -/
theorem isOver_opp (d : P.Dart) : P.isOver (P.opp d) = P.isOver d := by
  have h := P.isOver_rot d.1 (d.2 + 1)
  rw [P.isOver_rot d.1 d.2, Bool.not_not, add_assoc, one_add_one_eq_two] at h
  exact h

/-- Crossing over twice leads back. -/
theorem opp_opp (d : P.Dart) : P.opp (P.opp d) = d :=
  Prod.ext rfl (by
    show d.2 + 2 + 2 = d.2
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero])

/-- The undercrossing ends of a link diagram: the two ends of the lower strand at every crossing. -/
abbrev UnderEnd : Type := {d : P.Dart // P.isOver d = false}

/-- The other undercrossing end at the same crossing. -/
def throughCrossing : Perm (UnderEnd P) :=
  P.oppPerm.subtypePerm fun d => by
    show P.isOver (P.opp d) = false ↔ _
    rw [isOver_opp]

/-- Passing a crossing twice leads back. -/
theorem throughCrossing_throughCrossing (d : UnderEnd P) :
    throughCrossing P (throughCrossing P d) = d :=
  Subtype.ext (opp_opp P d.1)

/-- The two undercrossing ends at a crossing are different. -/
theorem throughCrossing_ne (d : UnderEnd P) : throughCrossing P d ≠ d := fun h => by
  have : d.1.2 + 2 = d.1.2 + 0 :=
    (congrArg (fun x : UnderEnd P => x.1.2) h).trans (add_zero _).symm
  exact absurd (add_left_cancel this) (by decide)

/-- Follow the link over the crossings to the next undercrossing and turn round: this leads back. -/
theorem firstReturn_throughCrossing_firstReturn (d : UnderEnd P) :
    firstReturn (P.edgePerm * P.oppPerm) (fun d => P.isOver d = false) (throughCrossing P
      (firstReturn (P.edgePerm * P.oppPerm) (fun d => P.isOver d = false) d)) =
        throughCrossing P d := by
  obtain ⟨j, hj, hj'⟩ := exists_firstReturn_eq (P.edgePerm * P.oppPerm) d
  set g := P.edgePerm * P.oppPerm
  set f := firstReturn g fun d => P.isOver d = false
  have hback : ∀ k ≤ j + 1, g^[k] (P.opp (f d).1) = P.opp (g^[j + 1 - k] d.1) := by
    intro k
    induction k with
    | zero => exact fun _ => congrArg P.opp hj
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega),
        show j + 1 - k = j + 1 - (k + 1) + 1 by omega, Function.iterate_succ_apply']
      show P.edge (P.opp (P.opp (P.edge (P.opp _)))) = _
      rw [opp_opp, P.edge_edge]
  refine firstReturn_eq (j := j) ((hback _ le_rfl).trans ?_) fun i hi => ?_
  · rw [Nat.sub_self]
    rfl
  · rw [show (throughCrossing P (f d)).1 = P.opp (f d).1 from rfl, hback _ (by omega), isOver_opp,
      show j + 1 - (i + 1) = j - i - 1 + 1 by omega]
    exact hj' _ (by omega)

/-- Following the link to the next undercrossing is no turn: an orientation of the link that leaves
at an end still does so later. -/
theorem firstReturn_ne_throughCrossing (d : UnderEnd P) :
    firstReturn (P.edgePerm * P.oppPerm) (fun d => P.isOver d = false) d ≠ throughCrossing P d := by
  intro h
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨j, hj, -⟩ := exists_firstReturn_eq (P.edgePerm * P.oppPerm) d
  have hout : ∀ k (x : P.Dart), o.out ((P.edgePerm * P.oppPerm)^[k] x) = o.out x := by
    intro k
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, ih]
      show o.out (P.edge (P.opp x)) = _
      rw [o.out_edge, o.out_opp, Bool.not_not]
  have h1 := (congrArg o.out (hj.symm.trans (congrArg Subtype.val h))).symm.trans (hout _ _)
  rw [show (throughCrossing P d).1 = P.opp d.1 from rfl, o.out_opp] at h1
  exact Bool.not_ne_self _ h1

end FurtherTheory
