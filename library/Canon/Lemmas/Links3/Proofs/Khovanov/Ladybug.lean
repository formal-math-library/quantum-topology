import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# Ladybug configurations on the two kinds of diagram codes

A proof of the library speaks of ladybug configurations of an unoriented diagram
`Canon.UnorientedDiagram`, in the state given by a set of crossings; the official notion
`KhovanovB.IsLadybug` speaks of a planar code `Diagram.PD` and of a state as a function. A planar
diagram and its code have the same ladybug configurations, in either direction of the translation.

## Main results

* `Published3.Links.Ladybug.isLadybug_ofUnoriented_iff`: a planar diagram read as a code.
* `Published3.Links.Ladybug.isLadybug_toUnoriented_iff`: a code read as a diagram.
-/

open Diagram Diagram.PD

namespace Published3.Links.Ladybug

/-- All darts of two crossings lie on one circle of a state exactly when the darts `0` and `2` of
the two crossings do. -/
theorem forall_dartCircle_eq_iff (D : PD) (s : D.State) (a b : D.Crossing) :
    (∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) ↔
      D.dartCircle s (a, 2) = D.dartCircle s (a, 0) ∧
        D.dartCircle s (b, 0) = D.dartCircle s (a, 0) ∧
          D.dartCircle s (b, 2) = D.dartCircle s (a, 0) := by
  refine ⟨fun h => ⟨(h 2 0).trans (h 0 0).symm, (h 0 0).symm, (h 0 2).symm⟩, ?_⟩
  rintro ⟨ha, hb, hb'⟩ i j
  have key : ∀ (c : D.Crossing), D.dartCircle s (c, 2) = D.dartCircle s (c, 0) →
      ∀ k, D.dartCircle s (c, k) = D.dartCircle s (c, 0) := fun c hc k => by
    rcases D.dartCircle_rot_cases s c k with h | h
    · exact h.1.symm
    · exact h.2.symm.trans hc
  exact (key a ha i).trans (hb.symm.trans (key b (hb'.trans hb.symm) j).symm)

/-- **Ladybug configurations of a planar diagram read as a code.** Two crossings form a ladybug
configuration in a state of the code exactly when they do in the diagram, in the set of crossings
that the state smooths in the second way. -/
theorem isLadybug_ofUnoriented_iff (E : Canon.UnorientedDiagram) (h : E.IsPlanar)
    (s : (ofUnoriented E h).State) (a b : (ofUnoriented E h).Crossing) :
    KhovanovB.IsLadybug (ofUnoriented E h) s a b ↔
      Canon.LinkHomology.IsLadybug E (trueSet s) a b := by
  have mem : ∀ {n : ℕ} (s : Fin n → Bool) (c : Fin n), s c = false ↔ c ∉ trueSet s := fun s c => by
    simp [trueSet]
  have hins : trueSet (n := E.numCrossings) (Function.update s a true) =
      insert a (trueSet (n := E.numCrossings) s) := trueSet_update s a
  refine and_congr Iff.rfl (and_congr (mem s a) (and_congr (mem s b) ?_))
  rw [forall_dartCircle_eq_iff, and_assoc, and_assoc]
  refine and_congr (dartCircle_ofUnoriented_eq_iff E h s _ _)
    (and_congr (dartCircle_ofUnoriented_eq_iff E h s _ _)
      (and_congr (dartCircle_ofUnoriented_eq_iff E h s _ _) (not_congr ?_)))
  exact (dartCircle_ofUnoriented_eq_iff E h _ _ _).trans (Iff.of_eq (congrArg
    (fun B => E.circleThrough B (b, 0) = E.circleThrough B (b, 2)) hins))

/-- Ladybug configurations are kept by relabellings of a code. -/
theorem isLadybug_relabelState_iff {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (s : D.State) (a b : D.Crossing) :
    KhovanovB.IsLadybug D' (KhovanovB.CubeRelabel.relabelState e s) (e a) (e b) ↔
      KhovanovB.IsLadybug D s a b := by
  have hst : ∀ c, KhovanovB.CubeRelabel.relabelState e s (e c) = s c := fun c => by simp
  have hd : ∀ (t : D.State) (c c' : D.Crossing) (i j : ZMod 4),
      D'.dartCircle (KhovanovB.CubeRelabel.relabelState e t) (e c, i + r c) =
        D'.dartCircle (KhovanovB.CubeRelabel.relabelState e t) (e c', j + r c') ↔
      D.dartCircle t (c, i) = D.dartCircle t (c', j) := fun t c c' i j =>
    h.dartCircle_dartEquiv_eq_iff t (c, i) (c', j)
  refine and_congr (not_congr e.apply_eq_iff_eq) (and_congr (by rw [hst]) (and_congr (by rw [hst])
    (and_congr ⟨fun H i j => (hd s a b i j).1 (H _ _), fun H i j => ?_⟩ (not_congr ?_))))
  · have := (hd s a b (i - r a) (j - r b)).2 (H _ _)
    rwa [sub_add_cancel, sub_add_cancel] at this
  · rw [← KhovanovB.CubeRelabel.relabelState_update, ← hd, zero_add]
    rcases D'.dartCircle_rot_cases (KhovanovB.CubeRelabel.relabelState e (Function.update s a true))
      (e b) (r b) with hb | hb
    · rw [hb.1, hb.2]
    · rw [hb.1, hb.2]
      exact eq_comm

/-- **Ladybug configurations of a code read as a diagram.** Two crossings form a ladybug
configuration in a state of a code exactly when they do in the unoriented diagram that the code
gives, in the set of crossings that the state smooths in the second way. -/
theorem isLadybug_toUnoriented_iff (P : PD) (s : P.State) (a b : P.Crossing) :
    KhovanovB.IsLadybug P s a b ↔
      Canon.LinkHomology.IsLadybug P.toUnoriented (trueSet s) a b := by
  have h : (ofUnoriented P.toUnoriented P.isPlanar_toUnoriented).IsIsoVia P (Equiv.refl _)
      P.slotShift := by
    refine ⟨rfl, fun c i => (P.slotMap_edge_toUnoriented (c, i)).symm, fun c i => ?_⟩
    refine (P.isOver_slotMap (c, i)).trans ?_
    show _ = overOfOdd (fun _ => true) (c, i)
    simp [overOfOdd]
  exact (isLadybug_relabelState_iff h s a b).trans
    (isLadybug_ofUnoriented_iff P.toUnoriented P.isPlanar_toUnoriented s a b)

end Published3.Links.Ladybug
