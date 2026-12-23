/-
The all-x oriented resolution at a third move with one negative crossing.
-/
import Canon.Lemmas.Khovanov.Transverse.RelabelClass
import Canon.Lemmas.Khovanov.Transverse.TriangleConfiguration

/-!
# The oriented resolution at a braid relation with one negative letter

At Lee's third move with the negative crossing `c` last, the oriented resolution gives the
1-smoothing to `c`, so its enhanced state with all labels `x` lies in the part that Lee's map
identifies by the isotopy alone.  The diagrams of the move are relabellings of closure diagrams,
and corresponding crossings have the same sign.

## Main results

* `KhovanovB.single_allX_mem_range_resolveIncl`: the part of the oriented resolution.
* `Braid.isIsoVia_triangleDiagram`, `Braid.isIsoVia_triangleDiagram'`: the two diagrams are
  relabellings of closure diagrams.
* `Braid.sign_triangleEquiv`: corresponding crossings have the same sign.
-/

namespace KhovanovB

open Diagram

universe u

/-- The oriented resolution with all labels `x` lies in the part with the 1-smoothing at a
negative crossing. -/
theorem single_allX_mem_range_resolveIncl (R : Type u) [CommRing R] {D : PD} (o : D.Orientation)
    {c : D.Crossing} (hc : D.sign o c = -1) :
    (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1 : EnhancedState D → R) ∈
      LinearMap.range (resolveIncl R D c true) :=
  ⟨Pi.single ⟨fun k => D.seifertResolution o (PD.skip c k), fun _ => true⟩ 1,
    resolveIncl_single_allX R (by simp [PD.seifertResolution, hc]) (fun _ => rfl) 1⟩

end KhovanovB

namespace Braid

open Diagram KhovanovB

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1))

/-- The two words of the braid relation with one negative letter have the same length. -/
theorem length_negative_eq :
    (w ++ [(i, true), (j, true), (i, true)]).length =
        (w ++ [(i, true), (j, true), (i, false)]).length ∧
      (w ++ [(j, true), (i, true), (j, true)]).length =
        (w ++ [(j, false), (i, true), (j, true)]).length := by
  simp

/-- The first diagram of the move is a relabelling of the closure of
`w ++ [(i, true), (j, true), (i, false)]`. -/
theorem isIsoVia_triangleDiagram : ∃ e,
    (closureDiagram (w ++ [(i, true), (j, true), (i, false)])).IsIsoVia (triangleDiagram w i j) e
      fun _ => 0 := by
  have h := isIsoVia_crossingChange_of (W := w ++ [(i, true), (j, true), (i, true)])
    (W' := w ++ [(i, true), (j, true), (i, false)]) (length_negative_eq w i j).1
    (Triple.third w i j i) (fun m => ?_) (fun m => ?_)
  · exact ⟨_, by simpa [triangleDiagram] using h.symm.trans (PD.isIsoVia_renumber _
      (Equiv.swap (Triple.first w i j i) (Triple.second w i j i)))⟩
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hm : m.val < w.length
    · rw [List.getElem_append_left hm, List.getElem_append_left hm]
    · rcases Triple.eq_of_le w i j i m (not_lt.1 hm) with rfl | rfl | rfl <;>
        simp [Triple.first, Triple.second, Triple.third]
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hm : m.val < w.length
    · rw [if_neg (fun e => by simp [e, Triple.third] at hm), List.getElem_append_left hm,
        List.getElem_append_left hm]
    · rcases Triple.eq_of_le w i j i m (not_lt.1 hm) with rfl | rfl | rfl <;>
        simp [Triple.first, Triple.second, Triple.third]

/-- The second diagram of the move is a relabelling of the closure of
`w ++ [(j, false), (i, true), (j, true)]`. -/
theorem isIsoVia_triangleDiagram' : ∃ e,
    (closureDiagram (w ++ [(j, false), (i, true), (j, true)])).IsIsoVia (triangleDiagram' w i j) e
      fun _ => 0 := by
  have h := isIsoVia_crossingChange_of (W := w ++ [(j, true), (i, true), (j, true)])
    (W' := w ++ [(j, false), (i, true), (j, true)]) (length_negative_eq w i j).2
    (Triple.first w j i j) (fun m => ?_) (fun m => ?_)
  · exact ⟨_, by simpa [triangleDiagram'] using h.symm.trans (PD.isIsoVia_renumber _
      (Equiv.swap (Triple.first w j i j) (Triple.third w j i j)))⟩
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hm : m.val < w.length
    · rw [List.getElem_append_left hm, List.getElem_append_left hm]
    · rcases Triple.eq_of_le w j i j m (not_lt.1 hm) with rfl | rfl | rfl <;>
        simp [Triple.first, Triple.second, Triple.third]
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hm : m.val < w.length
    · rw [if_neg (fun e => by simp [e, Triple.first] at hm), List.getElem_append_left hm,
        List.getElem_append_left hm]
    · rcases Triple.eq_of_le w j i j m (not_lt.1 hm) with rfl | rfl | rfl <;>
        simp [Triple.first, Triple.second, Triple.third]

/-- The crossings of the two diagrams correspond with their signs. -/
theorem sign_triangleEquiv (k : (triangleDiagram w i j).Crossing) :
    (triangleDiagram' w i j).sign (triangleOrientation' w i j) (triangleEquiv w i j k) =
      (triangleDiagram w i j).sign (triangleOrientation w i j) k := by
  have h := isOver_triangleEquiv w i j (k, 1)
  rw [add_zero] at h
  have hover : (triangleDiagram' w i j).oddOver (triangleEquiv w i j k) =
      (triangleDiagram w i j).oddOver k := h
  unfold PD.sign
  rw [hover]
  rfl

end Braid
