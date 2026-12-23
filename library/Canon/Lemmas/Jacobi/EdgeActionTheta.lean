import Canon.Lemmas.Jacobi.EdgeAction
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.TwoChords

/-!
# The theta graph inserted into a chord

The chord diagram with one chord, with the theta graph inserted into its chord, is the wheel with
two spokes on the Wilson loop: a chord with a bubble. Its class is twice the difference of two
chords side by side and two crossing chords, and is not zero in characteristic zero.
-/

noncomputable section

namespace Jacobi

namespace SmallDiagram

open Diagram TangleDiagram TangleSpace

/-- The graph obtained by putting the theta graph into the chord: the edge between the slots `0`
of the two vertices of the theta graph and the chord are cut and joined crosswise. -/
def thetaStrut : Diagram (Fin 2 ⊕ strut.V) strut.L :=
  (theta.connSum strut.graph (Sum.inl (0, 0)) (Sum.inr (0 : Fin 2))).relabelLegs
    (Equiv.emptySum Empty strut.L)

/-- Each of the two vertices of the theta graph put into the chord is joined to a leg. -/
theorem thetaStrut_legLinked : thetaStrut.LegLinked := by
  rintro (u | e)
  · fin_cases u
    · exact ⟨(1 : Fin 2), Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl 0, 0), rfl, rfl⟩⟩
    · exact ⟨(0 : Fin 2), Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl 1, 0), rfl, rfl⟩⟩
  · exact e.elim

/-- The chord with the theta graph put into it is the wheel with two spokes on the Wilson loop:
a chord with a bubble. -/
theorem iso_thetaStrut_wheelDiagram :
    Iso (fun _ : Unit => SiteKind.circle) (strut.withGraph thetaStrut thetaStrut_legLinked)
      (wheelDiagram 2) := by
  refine ⟨(Equiv.sumEmpty (Fin 2) Empty).trans (Equiv.swap 0 1), Equiv.refl _, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 2), 1] ([(0 : Fin 2), 1].map (Equiv.refl _))
    exact ⟨0, by decide⟩

variable (k : Type*) [Field k] [CharZero k]

/-- The chord with a bubble is not zero: it is twice the difference of two chords side by side
and two crossing chords. -/
theorem of_wheelDiagram_two_ne_zero :
    of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) ≠ 0 := by
  intro h
  rw [of_wheelDiagram_two, two_nsmul, ← two_smul k, smul_eq_zero] at h
  rcases h with h | h
  · exact two_ne_zero h
  · exact of_parallelChords_sub_of_crossedChords_ne_zero k h

/-- The edge insertion of the theta graph sends the chord diagram with one chord to the chord
with a bubble. -/
theorem edgeOp_theta_strut :
    edgeOp (fun _ : Unit => SiteKind.circle) (fun _ => nofun) (theta.cls k)
      (of k (fun _ : Unit => SiteKind.circle) strut) = of k _ (wheelDiagram 2) := by
  rw [edgeOp_cls_of_connected _ _ theta_connected connected_strut (Sum.inl (0, 0))
    (Sum.inr (0 : Fin 2)), edgeInsCls, ← cls_relabelLegs]
  exact (ofGraph_cls _ strut thetaStrut thetaStrut_legLinked).trans
    (of_iso iso_thetaStrut_wheelDiagram).symm

end SmallDiagram

end Jacobi
