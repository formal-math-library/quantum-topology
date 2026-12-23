import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Links3.Proofs.Diagram.CrossingChange
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Published3.Diagram.OrientedCrossing

/-!
# Changing and smoothing a crossing of an oriented diagram, in the two codes

An official oriented code is written as a `Canon.LinkDiagram` by `Diagram.PD.toLinkDiagram`, with
the slot `0` of every crossing where the lower strand comes in.  This carries the official crossing
change and the official oriented smoothing to those of `Canon.LinkDiagram`.

## Main results

* `Published3.Links.OrientedCrossing.toLinkDiagram_switchCrossing`: the crossing changes agree.
* `Published3.Links.OrientedCrossing.toLinkDiagram_smoothCrossing`: the oriented smoothings agree.
-/

namespace Published3.Links.OrientedCrossing

open Diagram Diagram.PD

/-- **The crossing changes of oriented diagrams agree**. -/
theorem toLinkDiagram_switchCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (switchCrossing X c).1.toLinkDiagram (switchCrossing X c).2 =
      (X.1.toLinkDiagram X.2).switchCrossing c :=
  CrossingChange.toLinkDiagram_crossingChange X.1 X.2 c

section Smoothing

/-- Following the edges and the arcs at one place, at most twice, commutes with a renaming. -/
theorem map_follow {α β ι : Type*} [DecidableEq ι] (F : α → β) {π : α → ι} {π' : β → ι}
    (hπ : ∀ x, π' (F x) = π x) {e p : α → α} {e' p' : β → β} (he : ∀ x, F (e x) = e' (F x))
    (hp : ∀ x, F (p x) = p' (F x)) (c : ι) (x : α) :
    F (if π (e x) ≠ c then e x else if π (e (p (e x))) ≠ c then e (p (e x))
      else e (p (e (p (e x))))) =
    if π' (e' (F x)) ≠ c then e' (F x) else if π' (e' (p' (e' (F x)))) ≠ c then e' (p' (e' (F x)))
      else e' (p' (e' (p' (e' (F x))))) := by
  simp only [← he, ← hp, hπ]
  split_ifs <;> rfl

variable (P : PD) (o : P.Orientation) (c : P.Crossing)

/-- The smoothing along the orientation is the `A`-smoothing at a positive crossing and the
`B`-smoothing at a negative one. -/
theorem orientedState_eq : P.orientedState o c = !P.isPositiveAt o c := by
  rw [P.orientedState_apply]
  show _ = !((o.out (c, 0) == o.out (c, 1)) != P.oddOver c)
  generalize (o.out (c, 0) == o.out (c, 1)) = a
  cases a <;> cases P.oddOver c <;> rfl

/-- The arcs of the smoothings, between slots and between darts. -/
theorem slotDart_arcPartner (b : Bool) (x : Fin P.numCrossings × Fin 4) :
    P.slotDart o ((P.toLinkDiagram o).arcPartner b x) = P.smooth (fun _ => b) (P.slotDart o x) := by
  refine (P.slotDart_smoothPartner o _ x).trans ?_
  refine congrArg (fun s : P.State => P.smooth s (P.slotDart o x)) (funext fun c => ?_)
  cases b
  · exact (decide_eq_false_iff_not (p := c ∈ (∅ : Finset P.Crossing))).2 (Finset.notMem_empty c)
  · exact (decide_eq_true_iff (p := c ∈ (Finset.univ : Finset P.Crossing))).2 (Finset.mem_univ c)

/-- The edges that bypass a smoothed crossing, between slots and between darts. -/
theorem slotDart_bypass (b : Bool) (x : Fin P.numCrossings × Fin 4) (hx : x.1 ≠ c) :
    P.slotDart o ((P.toLinkDiagram o).bypass c b x) = P.resolveEdge c b (P.slotDart o x) := by
  exact (map_follow (π := Prod.fst) (π' := Prod.fst) (P.slotDart o) (fun _ => rfl)
    (P.slotDart_toLinkDiagram_edge o) (slotDart_arcPartner P o b) c x).trans (if_neg hx).symm

/-- A code written with the slot `0` where the lower strand comes in, and read back, has the
crossings of the code, with the names of the darts turned. -/
theorem isIsoVia_toLinkDiagram :
    (ofUnoriented (P.toLinkDiagram o).toUnorientedDiagram (P.toLinkDiagram_isPlanar o)).IsIsoVia P
      (Equiv.refl _) (P.underInPos o) := by
  have hs : ∀ (c : P.Crossing) (s : ZMod 4), P.slotDart o (c, s) = (c, s + P.underInPos o c) :=
    fun c s => Prod.ext rfl (add_comm _ _)
  refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
  · exact ((congrArg P.edge (hs c i)).symm.trans
      (P.slotDart_toLinkDiagram_edge o (c, i)).symm).trans (hs _ _)
  · refine (congrArg P.isOver (hs c i)).symm.trans ((P.isOver_slotDart o (c, i)).trans ?_)
    have key : ∀ i : Fin 4, decide (i = 1 ∨ i = 3) = (decide (i = 1 ∨ i = 3) == true) := by decide
    exact key i

/-- As many circles close up at a smoothed crossing in the two codes. -/
theorem resolveLoops_eq (b : Bool) : P.resolveLoops c b = (P.toLinkDiagram o).loopsAt c b :=
  (Nat.add_left_cancel ((isIsoVia_toLinkDiagram P o).resolve c b).1).symm.trans
    (CodeSmoothing.resolveLoops_ofUnoriented _ (P.toLinkDiagram_isPlanar o) c b)

/-- The slots away from a crossing, in the numbering of the smoothed diagram. -/
theorem skip_slotsAway (D : Canon.UnorientedDiagram) (c : Fin D.numCrossings)
    (z : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    (skip c (D.slotsAway c z).1, (D.slotsAway c z).2) = z.1 :=
  Prod.ext ((congrArg (skip c) (CodeSmoothing.unskip_eq_skipEquiv c z.1.1 z.2).symm).trans
    (skip_unskip c z.1.1 z.2)) rfl

/-- The slots of a smoothed diagram are those of the diagram away from the crossing. -/
theorem resolveDart_slotDart (x : Fin (P.numCrossings - 1) × Fin 4) :
    P.resolveDart c (P.orientedState o c) ((P.resolve c (P.orientedState o c)).slotDart
      (smoothingOrientation ⟨P, o⟩ c) x) = P.slotDart o (skip c x.1, x.2) := rfl

end Smoothing

/-- **The oriented smoothings agree**: the official oriented code with the crossing `c` smoothed
along the orientation, written with the slot `0` of every crossing where the lower strand comes in,
is the oriented code written in the same way and smoothed at `c`. -/
theorem toLinkDiagram_smoothCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (smoothCrossing X c).1.toLinkDiagram (smoothCrossing X c).2 =
      (X.1.toLinkDiagram X.2).smooth c := by
  obtain ⟨P, o⟩ := X
  have hb := orientedState_eq P o c
  have hl : P.resolveLoops c (P.orientedState o c) =
      (P.toLinkDiagram o).loopsAt c (!P.isPositiveAt o c) := by
    rw [hb]
    exact resolveLoops_eq P o c _
  refine Canon.LinkDiagram.mk_congr (congrArg (P.loops + ·) hl) (Equiv.ext fun x => ?_)
    (funext fun i => ?_)
  · refine ((P.resolve c (P.orientedState o c)).slotDart (smoothingOrientation ⟨P, o⟩ c)).injective
      (P.resolveDart_injective c (P.orientedState o c) ?_)
    obtain ⟨z, rfl⟩ := ((P.toLinkDiagram o).slotsAway c).surjective x
    have h₁ := (congrArg (P.resolveDart c (P.orientedState o c))
      ((P.resolve c (P.orientedState o c)).slotDart_toLinkDiagram_edge
        (smoothingOrientation ⟨P, o⟩ c) ((P.toLinkDiagram o).slotsAway c z))).trans
      ((P.resolveDart_edge c (P.orientedState o c) _).trans (congrArg
        (P.resolveEdge c (P.orientedState o c)) ((resolveDart_slotDart P o c _).trans
          (congrArg (P.slotDart o) (skip_slotsAway (P.toLinkDiagram o).toUnorientedDiagram c z)))))
    have h₂ : P.slotDart o ((P.toLinkDiagram o).bypass c (!P.isPositiveAt o c) z.1) =
        P.resolveEdge c (P.orientedState o c) (P.slotDart o z.1) := by
      rw [hb]
      exact slotDart_bypass P o c _ z.1 z.2
    have h₃ : ((P.toLinkDiagram o).slotsAway c).permCongr ((P.toLinkDiagram o).bypassPerm c
        (!P.isPositiveAt o c)) ((P.toLinkDiagram o).slotsAway c z) =
        (P.toLinkDiagram o).slotsAway c ((P.toLinkDiagram o).bypassPerm c
          (!P.isPositiveAt o c) z) :=
      congrArg (fun y => (P.toLinkDiagram o).slotsAway c ((P.toLinkDiagram o).bypassPerm c
        (!P.isPositiveAt o c) y)) (((P.toLinkDiagram o).slotsAway c).symm_apply_apply z)
    refine h₁.trans (h₂.symm.trans ((congrArg (P.slotDart o) (skip_slotsAway
      (P.toLinkDiagram o).toUnorientedDiagram c ((P.toLinkDiagram o).bypassPerm c
        (!P.isPositiveAt o c) z)).symm).trans ?_))
    exact congrArg (fun y => P.slotDart o (skip c y.1, y.2)) h₃.symm
  · exact congrArg (P.isPositiveAt o) (Fin.ext (skip_val c i))

end Published3.Links.OrientedCrossing
