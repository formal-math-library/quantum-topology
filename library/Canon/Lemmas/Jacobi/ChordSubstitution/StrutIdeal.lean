/-
The strut acts as the chord.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Clauses
import Canon.Lemmas.Jacobi.ChordSubstitution.MapChord
import Canon.Lemmas.SkeinStructure.LoopExpansion.WheeledLog
import Canon.Lemmas.StatementNotions.Jacobi.OneChordSeries

/-!
# Open diagrams modulo the strut

The Wheeling isomorphism takes the strut to the circle with one chord. So the algebra of open Jacobi
diagrams modulo the strut is the algebra of diagrams on a circle modulo one chord, where invariants
of knots without a framing take their values.

## Main results

* `Jacobi.exists_algEquiv_openStrut`

See more: Chmutov, Duzhin and Mostovoy, *Introduction to Vassiliev knot invariants*, 5.8.2.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram StatementNotions.StrutBubble

variable (k : Type*) [Field k] [CharZero k]

/-- The Wheeling map takes the strut to the circle with one chord. -/
theorem completedWheeling_openStrut : completedWheeling k (openStrut k) = oneChordSeries k := by
  have h : GradedCompletion.mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => wheelingMap_mem_degreePart k () (Or.inl rfl) hx) (openStrut k) =
        openStrut k := GradedCompletion.ext fun d => by
    rw [GradedCompletion.component_mapL, component_openStrut]
    split_ifs
    · exact wheelingMap_of_strut k
    · exact map_zero _
  rw [completedWheeling, LinearMap.comp_apply, h]
  refine GradedCompletion.ext fun N => Eq.symm ?_
  refine ((isPerChordSubstitution_id k).2 1 (fun _ => 0) isCode_oneChord (oneChordSeries k)
    (GradedCompletion.component_ofHomogeneous_self _ _) (fun d hd => by
      rw [oneChordSeries, GradedCompletion.component_ofHomogeneous, if_neg hd]) N).trans ?_
  rw [substitutedChords_chord (isTwoLegged_openStrut k), completedSymmetrization,
    GradedCompletion.component_mapL]

/-- **The open diagrams modulo the strut are the diagrams on a circle modulo one chord**: an
isomorphism of algebras from the series of open diagrams to the series of diagrams on a circle, the
Wheeling map, takes the strut to the chord, and the multiples of the strut to those of the chord. -/
theorem exists_algEquiv_openStrut :
    ∃ e : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk) ≃ₐ[k]
        GradedCompletion (degreePart k fun _ : Unit => SiteKind.circle),
      (∀ x, e x = completedWheeling k x) ∧ e (openStrut k) = oneChordSeries k ∧
        ∀ x, openStrut k ∣ x ↔ oneChordSeries k ∣ e x := by
  obtain ⟨e, he⟩ := SkeinStructure.LoopExpansion.exists_algEquiv_completedWheeling k
  have h : e (openStrut k) = oneChordSeries k := (he _).symm.trans (completedWheeling_openStrut k)
  exact ⟨e, fun x => (he x).symm, h, fun x => by rw [← h, map_dvd_iff]⟩

end Jacobi

end
