import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.Skein
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# Crossing changes of the two codes of link diagrams

The codes `Canon.UnorientedDiagram` keep the over strands on the odd slots, so a crossing is changed
by turning its slots by one; the official codes `Diagram.PD` carry labels over and under, and a
crossing is changed by exchanging the labels of its four darts.  In an oriented code
`Canon.LinkDiagram` the slot `0` is where the lower strand comes in, and the slots are turned so
that this holds for the new lower strand.

## Main results

* `Published3.Links.CrossingChange.isIso_toUnoriented_crossingChange`,
  `iso_ofUnoriented_switchCrossing`: the crossing changes of unoriented diagrams agree.
* `Published3.Links.CrossingChange.toLinkDiagram_crossingChange`,
  `isoCarrying_switchCrossing`: the crossing changes of oriented diagrams agree.
-/

namespace Published3.Links.CrossingChange

open Diagram.PD

/-- **The crossing changes agree**: an official code with the crossing `c` changed, read with the
over strands on the odd slots, is the code read in the same way with its crossing `c` switched, up
to a half turn at `c`. -/
theorem isIso_toUnoriented_crossingChange (P : Diagram.PD) (c : P.Crossing) :
    (P.crossingChange c).toUnoriented.IsIso (P.toUnoriented.switchCrossing c) := by
  let k : P.Crossing → Fin 4 := fun d => if d = c then 1 else 0
  let r : P.Crossing → Bool := fun d => if d = c then !P.oddOver d else false
  let φ : Fin P.numCrossings × Fin 4 → Fin P.numCrossings × Fin 4 :=
    fun x => (x.1, x.2 + if r x.1 then 2 else 0)
  let R := P.toUnoriented.rotateSlots k
  have hφ : ∀ x, P.slotMap (R (φ x)) = (P.crossingChange c).slotMap x := by
    rintro ⟨d, s⟩
    refine Prod.ext rfl ?_
    show s + (if (if d = c then !P.oddOver d else false) then 2 else 0) +
        (if d = c then (1 : Fin 4) else 0) + (if P.oddOver d then 0 else 1) =
      s + if (if d = c then !P.oddOver d else P.oddOver d) then 0 else 1
    generalize P.oddOver d = b
    by_cases h : d = c
    · simp only [if_pos h]
      revert b s
      decide
    · simp only [if_neg h]
      revert b s
      decide
  refine ⟨rfl, Equiv.refl _, r, fun x => ?_⟩
  refine R.injective (P.slotMap.injective ?_)
  have h₁ : P.slotMap (R (φ ((P.crossingChange c).toUnoriented.edge x))) =
      P.edge ((P.crossingChange c).slotMap x) :=
    (hφ _).trans ((P.crossingChange c).slotMap_edge_toUnoriented x)
  have h₂ : P.slotMap (R ((P.toUnoriented.switchCrossing c).edge (φ x))) =
      P.edge (P.slotMap (R (φ x))) :=
    (congrArg P.slotMap (R.apply_symm_apply _)).trans (P.slotMap_edge_toUnoriented _)
  exact h₁.trans ((congrArg P.edge (hφ x)).symm.trans h₂.symm)

/-- **The crossing changes agree**: a planar code with the crossing `c` switched, read as an
official code, is the official code with the crossing `c` changed, up to the names of the darts at
`c`. -/
theorem iso_ofUnoriented_switchCrossing {D : Canon.UnorientedDiagram} (h : D.IsPlanar)
    (c : Fin D.numCrossings) :
    (ofUnoriented (D.switchCrossing c) (h.rotate _)).Iso ((ofUnoriented D h).crossingChange c) := by
  let k : Fin D.numCrossings → ZMod 4 := fun d => if d = c then 1 else 0
  refine ⟨rfl, Equiv.refl _, k, fun d i => ((D.rotateSlots k).apply_symm_apply _).symm, ?_⟩
  have hk : ∀ (d : Fin D.numCrossings) (i : ZMod 4),
      ((ofUnoriented D h).crossingChange c).isOver (d, i + k d) =
        overOfOdd (fun _ => true) (d, i) := by
    intro d i
    have key : ∀ i : ZMod 4, (!(decide (i + 1 = 1 ∨ i + 1 = 3) == true)) =
        (decide (i = 1 ∨ i = 3) == true) := by decide
    by_cases hd : d = c
    · refine (if_pos hd).trans ?_
      rw [show k d = 1 from if_pos hd]
      exact key i
    · refine (if_neg hd).trans ?_
      rw [show k d = 0 from if_neg hd, add_zero]
      rfl
  exact hk

/-- **The crossing changes of oriented diagrams agree**: the official oriented code with the
crossing `c` changed, written with the slot `0` where the lower strand comes in, is the oriented
code written in the same way with its crossing `c` switched. -/
theorem toLinkDiagram_crossingChange (P : Diagram.PD) (o : P.Orientation) (c : P.Crossing) :
    (P.crossingChange c).toLinkDiagram (o.crossingChange c) =
      (P.toLinkDiagram o).switchCrossing c := by
  let k : P.Crossing → Fin 4 := fun d => if d = c then (if P.isPositiveAt o c then 3 else 1) else 0
  have key : ∀ (b a₀ a₁ : Bool) (s : Fin 4),
      (bif !b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
        (ZMod.finEquiv 4) s =
      (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
        (ZMod.finEquiv 4) (s + if (a₀ == a₁) != b then 3 else 1) := by decide
  have hu : ∀ (d : P.Crossing) (s : Fin 4),
      (P.crossingChange c).underInPos (o.crossingChange c) d + (ZMod.finEquiv 4) s =
        P.underInPos o d + (ZMod.finEquiv 4) (s + k d) := by
    intro d s
    show (bif (if d = c then !P.oddOver d else P.oddOver d) then (bif o.out (d, 0) then 2 else 0)
      else (bif o.out (d, 1) then 3 else 1)) + (ZMod.finEquiv 4) s = _
    by_cases hd : d = c
    · rw [if_pos hd, show k d = if P.isPositiveAt o c then 3 else 1 from if_pos hd, ← hd]
      exact key _ _ _ s
    · rw [if_neg hd, show k d = 0 from if_neg hd, add_zero]
      rfl
  have hp : ∀ d : P.Crossing, (P.crossingChange c).isPositiveAt (o.crossingChange c) d =
      if d = c then !P.isPositiveAt o d else P.isPositiveAt o d := by
    intro d
    show ((o.out (d, 0) == o.out (d, 1)) != if d = c then !P.oddOver d else P.oddOver d) = _
    split
    · exact Bool.bne_not _ _
    · rfl
  have hk : (P.crossingChange c).slotDart (o.crossingChange c) =
      ((P.toLinkDiagram o).rotateSlots k).trans (P.slotDart o) :=
    Equiv.ext fun x => Prod.ext rfl (hu x.1 x.2)
  refine Canon.LinkDiagram.mk_congr rfl ?_ (funext hp)
  rw [hk]
  rfl

/-- **The crossing changes of oriented diagrams agree**: a planar oriented code with the crossing
`c` switched, read as an official code with directions, is the official code with the crossing `c`
changed and the same directions, up to the names of the darts at `c`. -/
theorem isoCarrying_switchCrossing {D : Canon.LinkDiagram} (h : D.IsPlanar)
    (c : Fin D.numCrossings) :
    (ofUnoriented (D.switchCrossing c).toUnorientedDiagram (h.rotate _)).IsoCarrying
      ((ofUnoriented D.toUnorientedDiagram h).crossingChange c)
      (ofLinkOrientation (D.switchCrossing c) (h.rotate _)).out
      ((ofLinkOrientation D h).crossingChange c).out := by
  let k : Fin D.numCrossings → ZMod 4 := fun d => if d = c then (if D.isPositive c then 3 else 1)
    else 0
  have key : ∀ (b : Bool) (i : ZMod 4), (!(decide (i + (if b then 3 else 1) = 1 ∨
      i + (if b then 3 else 1) = 3) == true)) = (decide (i = 1 ∨ i = 3) == true) := by decide
  have key' : ∀ (b : Bool) (i : Fin 4), (![false, b, true, !b] (i + if b then 3 else 1)) =
      ![false, !b, true, !!b] i := by decide
  refine ⟨rfl, Equiv.refl _, k, fun d i => ((D.rotateSlots k).apply_symm_apply _).symm, ?_, ?_⟩
  · intro d i
    change Fin D.numCrossings at d
    show (if d = c then !(decide (i + k d = 1 ∨ i + k d = 3) == true) else
      (decide (i + k d = 1 ∨ i + k d = 3) == true)) = (decide (i = 1 ∨ i = 3) == true)
    by_cases hd : d = c
    · rw [if_pos hd, show k d = if D.isPositive c then 3 else 1 from if_pos hd]
      exact key _ i
    · rw [if_neg hd, show k d = 0 from if_neg hd, add_zero]
  · intro d i
    change Fin D.numCrossings at d
    show (![false, D.isPositive d, true, !D.isPositive d] : Fin 4 → Bool) (i + k d) =
      (![false, if d = c then !D.isPositive d else D.isPositive d, true,
        !if d = c then !D.isPositive d else D.isPositive d] : Fin 4 → Bool) i
    by_cases hd : d = c
    · rw [if_pos hd, show k d = if D.isPositive c then 3 else 1 from if_pos hd, ← hd]
      exact key' _ i
    · rw [if_neg hd, show k d = 0 from if_neg hd, add_zero]

end Published3.Links.CrossingChange
