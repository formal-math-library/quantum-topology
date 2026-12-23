import Canon.Lemmas.Links.Proofs.Virtual.CuspValue
import Canon.Lemmas.Virtual.Arrow.DiagramLoops
import Canon.Published.Virtual.StateSplice

/-!
# The states of the arrow polynomial as splicings in two versions

A state of an oriented virtual link diagram is recorded by the pairing of the ends of strands at the
crossings and by the values of the cusps.

* `Published.Virtual.IsStateSplice` asks that some choice of smoothings gives the pairing and the
  values.
* `Virtual.Arrow.StateSplice` is a list of conditions at each crossing. It takes any link diagram
  with directions and any set of its crossings, which are then regarded as virtual.

## Main definition

* `Published.Links.StateSplice.diagramOf`: the oriented virtual link diagram that is made of an
  oriented link diagram and a set of its crossings.

## Main results

* `Published.Links.StateSplice.stateSplice_iff`: the two agree on every oriented virtual link
  diagram.
* `Published.Links.StateSplice.stateSplice_iff_diagramOf`: the second one, for any link diagram and
  any set of crossings, is the first one for the virtual link diagram made of them.
-/

open Diagram Finset Published.Virtual

namespace Published.Links.StateSplice

variable {D : PD}

/-- The weights of a state are the cusp weights at the ends that are joined to an end of the same
direction, and zero elsewhere. -/
theorem eq_smoothWeight {o : D.Orientation} {V : Finset D.Crossing} {σ : Equiv.Perm D.Dart}
    {w : D.Dart → ℤ} (h : Virtual.Arrow.StateSplice o V σ w) :
    w = Virtual.Arrow.smoothWeight D o σ := by
  funext ⟨c, i⟩
  rw [Virtual.Arrow.smoothWeight]
  by_cases hc : c ∈ V
  · obtain ⟨h1, h2⟩ := h.2.2.1 (c, i) hc
    rw [h2, h1, if_neg]
    rw [o.out_opp]
    exact Bool.not_ne_self _
  · rcases h.2.2.2 c hc with h' | h'
    · rw [(h' i).2.2, if_neg]
      rw [(h' i).1]
      exact Bool.not_ne_self _
    · rw [(h' i).2.2, if_pos (h' i).1]

/-- Around a crossing the partner of the first end determines the partners of the others. -/
private theorem partner_cases : ∀ out : ZMod 4 → Bool, out 2 = (!out 0) → out 3 = (!out 1) →
    ∀ i j k, (out j = (!out i) ∧ j ≠ i + 2 ∧ out k = (!out 0) ∧ k ≠ 0 + 2) ∨
      (out j = out i ∧ j ≠ i ∧ out k = out 0 ∧ k ≠ 0) →
        j = if (i = 1 ∨ i = 3) ↔ k = 1 then i - 1 else i + 1 := by
  decide

/-- The pairing of a state is the smoothing of a choice at the crossings that are not virtual. -/
theorem exists_eq_smooth {o : D.Orientation} {V : Finset D.Crossing} {σ : Equiv.Perm D.Dart}
    {w : D.Dart → ℤ} (h : Virtual.Arrow.StateSplice o V σ w) :
    ∃ s : D.State, ∀ d : D.Dart, d.1 ∉ V → σ d = D.smooth s d := by
  refine ⟨fun c => D.isOver (c, 0) == decide (σ (c, 0) = (c, 1)), ?_⟩
  rintro ⟨c, i⟩ hc
  have hfst : ∀ i, σ (c, i) = (c, (σ (c, i)).2) := fun i => Prod.ext (h.2.1 (c, i)) rfl
  have key := partner_cases (fun i => o.out (c, i)) (o.out_opp (c, 0)) (o.out_opp (c, 1)) i
    (σ (c, i)).2 (σ (c, 0)).2 (by
      rw [← hfst i, ← hfst 0]
      refine (h.2.2.2 c hc).imp (fun h' => ?_) fun h' => ?_
      · exact ⟨(h' i).1, fun e => (h' i).2.1 ((hfst i).trans (congrArg (Prod.mk c) e)),
          (h' 0).1, fun e => (h' 0).2.1 ((hfst 0).trans (congrArg (Prod.mk c) e))⟩
      · exact ⟨(h' i).1, fun e => (h' i).2.1 ((hfst i).trans (congrArg (Prod.mk c) e)),
          (h' 0).1, fun e => (h' 0).2.1 ((hfst 0).trans (congrArg (Prod.mk c) e))⟩)
  have h1 : σ (c, 0) = (c, 1) ↔ (σ (c, 0)).2 = 1 :=
    ⟨fun e => congrArg Prod.snd e, fun e => (hfst 0).trans (congrArg (Prod.mk c) e)⟩
  rw [hfst i, key, PD.smooth, D.isOver_eq c i, D.isOver_eq c 0]
  simp only [h1]
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  generalize (σ (c, 0)).2 = k
  cases D.oddOver c <;> by_cases hk : k = 1 <;> by_cases hi : i = 1 ∨ i = 3 <;>
    simp [hk, hi, h01, h03]

/-- **The states as splicings.** The pairing `σ` and the weights `w` satisfy
`Virtual.Arrow.StateSplice` for the virtual crossings of an oriented virtual link diagram exactly if
they satisfy `Published.Virtual.IsStateSplice`. -/
theorem stateSplice_iff (X : Virtual.OrientedDiagram) (σ : Equiv.Perm X.code.Dart)
    (w : X.code.Dart → ℤ) :
    Virtual.Arrow.StateSplice X.orientation (univ.filter fun c => X.isVirtual c = true) σ w ↔
      IsStateSplice X σ w := by
  have hw : ∀ s : X.State, cuspValue X s =
      Virtual.Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) := fun s =>
    funext fun e => (CuspValue.smoothWeight_eq_cuspValue X s e).symm
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_eq_smooth h
    have hσ : σ = X.smoothPerm fun c => s c.1 := by
      ext1 d
      by_cases hd : X.isVirtual d.1 = false
      · rw [hs d (by simp [hd])]
        exact (dif_pos hd : X.smooth (fun c => s c.1) d = _).symm
      · rw [(h.2.2.1 d (by simpa using hd)).1]
        exact (dif_neg hd : X.smooth (fun c => s c.1) d = _).symm
    exact ⟨_, hσ, by rw [hw, ← hσ, eq_smoothWeight h]⟩
  · rintro ⟨s, rfl, rfl⟩
    rw [hw]
    exact X.stateSplice s

/-- The oriented virtual link diagram with the arcs and the directions of `D`, whose virtual
crossings are those in `V`. The other crossings are those of `D`. -/
def diagramOf (o : D.Orientation) (V : Finset D.Crossing) : Virtual.OrientedDiagram where
  code :=
    { D with
      isOver := PD.overOfOdd fun c => !decide (c ∈ V) && D.oddOver c
      isOver_rot := PD.overOfOdd_rot _ }
  isVirtual c := decide (c ∈ V)
  oddOver_of_isVirtual c hc := by
    rw [PD.oddOver]
    simp [PD.overOfOdd, of_decide_eq_true hc]
  orientation := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- At a crossing that is not virtual the cusp weights are those of the given link diagram. -/
theorem cuspWeight_diagramOf (o : D.Orientation) {V : Finset D.Crossing} {d : D.Dart}
    (hd : d.1 ∉ V) :
    Virtual.Arrow.cuspWeight (diagramOf o V).code (diagramOf o V).orientation d =
      Virtual.Arrow.cuspWeight D o d := by
  obtain ⟨c, i⟩ := d
  have h : ∀ i, (diagramOf o V).code.isOver (c, i) = D.isOver (c, i) := fun i => by
    rw [D.isOver_eq]
    change (decide (i = 1 ∨ i = 3) == (!decide (c ∈ V) && D.oddOver c)) = _
    rw [decide_eq_false hd, Bool.not_false, Bool.true_and]
  have hs : (diagramOf o V).code.sign (diagramOf o V).orientation c = D.sign o c := by
    change (if (o.out (c, 0) == o.out (c, 1)) != (diagramOf o V).code.isOver (c, 1) then
      (1 : ℤ) else -1) = _
    rw [h]
    rfl
  change (diagramOf o V).code.sign (diagramOf o V).orientation c *
    ((bif (diagramOf o V).code.isOver (c, i) then 1 else -1) *
      (bif o.out (c, i) then -1 else 1)) = _
  rw [hs, h]
  rfl

/-- **The states as splicings, for any set of crossings.** The pairing `σ` and the weights `w`
satisfy `Virtual.Arrow.StateSplice` for a link diagram with directions and a set `V` of crossings
exactly if they satisfy `Published.Virtual.IsStateSplice` for the virtual link diagram in which the
crossings in `V` are virtual. -/
theorem stateSplice_iff_diagramOf (o : D.Orientation) (V : Finset D.Crossing)
    (σ : Equiv.Perm D.Dart) (w : D.Dart → ℤ) :
    Virtual.Arrow.StateSplice o V σ w ↔ IsStateSplice (diagramOf o V) σ w := by
  refine Iff.trans ?_ (stateSplice_iff (diagramOf o V) σ w)
  have hV : (univ.filter fun c => (diagramOf o V).isVirtual c = true) = V := by
    change (univ.filter fun c : D.Crossing => decide (c ∈ V) = true) = V
    simp
  rw [hV]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun c => forall_congr' fun hc => or_congr_right <| forall_congr' fun i => ?_
  have e := cuspWeight_diagramOf o (d := (c, i)) hc
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.trans e.symm⟩, fun h => ⟨h.1, h.2.1, h.2.2.trans e⟩⟩

end Published.Links.StateSplice
