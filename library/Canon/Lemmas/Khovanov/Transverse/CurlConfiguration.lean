/-
A positive stabilisation in Lee's position of the first Reidemeister move.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Stabilise
import Canon.Lemmas.Diagram.BigonSmoothings
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Khovanov.Transverse.MoveImages

/-!
# A positive stabilisation as a first move at the last crossing

The closure diagram of `succWord w ++ [(i, true)]`, `i` being the index of the new generator, has
a positive curl at its last crossing: the smoothing `1` of that crossing is the closure diagram of
`w` and the smoothing `0` is that diagram with a circle.  The oriented resolution with all labels
`x` is the one of `w` tensor `x`, a cycle supported on the smoothing `0`.

## Main results

* `Diagram.PD.ErasesVia.eq_of_val_eq`: erased codes with the same numbering are equal.
* `Braid.resolve_last_true`, `Braid.resolve_last_false`: the two smoothings.
* `Braid.addsCurl_resolve_last`: the move in the form of Lee's statement.
-/

namespace Diagram.PD

/-- Two codes obtained by erasing the same crossings, with the same numbering of the remaining
crossings and the same names of their darts, are equal. -/
theorem ErasesVia.eq_of_val_eq {D' D D₁ : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {f₁ : D₁.Crossing → D'.Crossing}
    (h : D'.ErasesVia cs D f fun _ => 0) (h₁ : D'.ErasesVia cs D₁ f₁ fun _ => 0)
    (hn : D.numCrossings = D₁.numCrossings) (hf : ∀ x, f₁ (Fin.cast hn x) = f x) : D = D₁ := by
  obtain ⟨hl, -, -, hedge, hover⟩ := h
  obtain ⟨hl₁, hinj, -, hedge₁, hover₁⟩ := h₁
  refine ext' hn (fun d => ?_) (fun d => ?_) (hl.trans hl₁.symm)
  · have h2 := hedge₁ (Fin.cast hn d.1) d.2
    rw [hf, hedge d.1 d.2] at h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (hinj ((hf _).trans h3).symm) (add_right_cancel h4.symm)
  · have h2 := hover₁ (Fin.cast hn d.1) d.2
    rw [hf] at h2
    exact h2.symm.trans (hover d.1 d.2)

end Diagram.PD

namespace Braid

open Diagram TensorProduct KhovanovB

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin (n + 1 - 1))

/-- The last crossing comes last. -/
theorem le_last (b : Bool) (c : Fin (succWord w ++ [(i, b)]).length) :
    c ≤ Stabilise.last w i b := by
  have hc := lt_of_lt_of_eq c.isLt (Stabilise.length_append w i b)
  exact Fin.le_def.2 (Nat.le_of_lt_succ hc)

variable (hi : i.val + 1 = n)

include hi

/-- Smoothing the crossing of a positive stabilisation by `1` gives the closure of `w`. -/
theorem resolve_last_true :
    (closureDiagram (succWord w ++ [(i, true)])).resolve (Stabilise.last w i true) true =
      closureDiagram w := by
  have he := PD.erasesVia_resolve_of_curl (closureDiagram (succWord w ++ [(i, true)]))
    (d := (Stabilise.last w i true, 0)) (β := true) (Stabilise.edge_last_zero hi)
    (Stabilise.isOver_last_zero w i true)
  have hn : ((closureDiagram (succWord w ++ [(i, true)])).resolve
      (Stabilise.last w i true) true).numCrossings = w.length :=
    (congrArg (· - 1) (Stabilise.length_append w i true)).trans (Nat.add_sub_cancel _ _)
  refine he.eq_of_val_eq (Stabilise.erasesVia w i true hi) hn fun x => Fin.ext ?_
  exact ((PD.skip_val (Stabilise.last w i true) x).trans
    (if_pos (lt_of_lt_of_eq x.isLt hn))).symm

/-- Smoothing it by `0` gives that diagram with a circle. -/
theorem resolve_last_false :
    (closureDiagram (succWord w ++ [(i, true)])).resolve (Stabilise.last w i true) false =
      ((closureDiagram (succWord w ++ [(i, true)])).resolve
        (Stabilise.last w i true) true).addLoop :=
  PD.resolve_eq_addLoop_of_curl (closureDiagram (succWord w ++ [(i, true)]))
    (d := (Stabilise.last w i true, 0)) (β := false) (Stabilise.edge_last_zero hi)
    (Stabilise.isOver_last_zero w i true)

/-- The move in the form that Lee's statement takes. -/
theorem addsCurl_resolve_last :
    PD.AddsCurl true
      ((closureDiagram (succWord w ++ [(i, true)])).resolve (Stabilise.last w i true) true)
      (closureDiagram (succWord w ++ [(i, true)])) := by
  rw [resolve_last_true w i hi]
  exact Stabilise.addsCurl w i true hi

end Braid
