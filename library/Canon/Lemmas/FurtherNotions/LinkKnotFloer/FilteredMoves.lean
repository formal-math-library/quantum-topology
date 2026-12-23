/-
Lemmas only: chains of moves through admissible diagrams that start at a filtered one.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.Lemmas.FloerAnalysis.BP.Assembly

/-!
# Chains of admissible moves from a filtered diagram

The further points of a diagram filter its hat complex.  A move to an admissible diagram keeps this,
by the equivalence of the hat complexes.  So the hat complexes at the two ends of a chain of moves
through admissible diagrams are filtered equivalent as soon as the points of the first diagram
filter.

## Main results

* `FurtherNotions.LinkKnotFloer.exists_finset_of_admissibleMoves`.
-/

open Set Relation FloerAnalysis FloerAnalysis.BP

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- The further points of a diagram with a filtered equivalent hat complex filter. -/
theorem vanishesOnPeriodic_of_areEquivalentForAllData (I : MoveInputs) {P Q : MarkedDiagram}
    (h : AreEquivalentForAllData P Q) (hP : P.1.VanishesOnPeriodic P.2) :
    Q.1.VanishesOnPeriodic Q.2 := by
  obtain ⟨A⟩ := I.nonempty_data P.1
  obtain ⟨A'⟩ := I.nonempty_data Q.1
  obtain ⟨G, G', hG, hG', he⟩ := h A A'
  obtain ⟨J, hJ, -⟩ := I.meet P.1 A G G hG hG
  obtain ⟨J', hJ', -⟩ := I.meet Q.1 A' G' G' hG' hG'
  exact ((he J J' hJ hJ').2.1 hP).1

/-- **One move** from a filtered diagram to an admissible one gives filtered equivalent hat
complexes, and the second diagram is filtered. -/
theorem isFiltered_of_isMove (I : MoveInputs) {P Q : MarkedDiagram} (hP : IsFiltered P)
    (hQ : Q.1.IsAdmissible)
    (h : PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    IsFiltered Q ∧ AreEquivalentForAllData P Q := by
  suffices H : IsFiltered Q from ⟨H, areEquivalentForAllData_of_isMove I hP H h⟩
  refine ⟨hQ, ?_⟩
  rcases h with ⟨e, he, hz⟩ | h | h | h | h
  · have := I.diffeomorphism P.1 Q.1 e P.2 he hP.1 fun p hp i => not_or.1 (hP.notMem_range p hp i)
    have hz' : P.2.map e.toEquiv.toEmbedding = Q.2 := Finset.coe_injective (by
      rw [Finset.coe_map]; exact hz)
    rw [hz'] at this
    exact vanishesOnPeriodic_of_areEquivalentForAllData I this hP.2
  · exact vanishesOnPeriodic_of_areEquivalentForAllData I
      (I.isotopy _ _ _ _ hP.notMem_range hP.1 hQ h) hP.2
  · exact vanishesOnPeriodic_of_areEquivalentForAllData I
      (I.handleslide _ _ _ _ hP.notMem_range hP.1 hQ h) hP.2
  · exact h.vanishesOnPeriodic_iff.1 hP.2
  · exact h.vanishesOnPeriodic_iff.2 hP.2

/-- **Chains of moves through admissible diagrams** that start at a filtered diagram end at a
filtered one with a filtered equivalent hat complex. -/
theorem exists_finset_of_admissibleMoves (I : MoveInputs) {D : PointedDiagram}
    {z : Finset D.Surface} (hD : IsFiltered ⟨D, z⟩) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
      PointedDiagram.IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) ⟨D, (z : Set D.Surface)⟩ Q) :
    ∃ z' : Finset Q.1.Surface, (z' : Set Q.1.Surface) = Q.2 ∧ IsFiltered ⟨Q.1, z'⟩ ∧
      AreEquivalentForAllData ⟨D, z⟩ ⟨Q.1, z'⟩ := by
  induction h with
  | refl => exact ⟨z, rfl, hD, areEquivalentForAllData_refl I hD⟩
  | @tail Q R _ hstep ih =>
    obtain ⟨y, hy, hQ, heq⟩ := ih
    have hfin : R.2.Finite := finite_of_isMove hstep.1 (hy ▸ y.finite_toSet)
    have hm : PointedDiagram.IsMove Q.1 (y : Set Q.1.Surface) R.1
        (hfin.toFinset : Set R.1.Surface) := by
      rw [hy, hfin.coe_toFinset]
      exact hstep.1
    have hR := isFiltered_of_isMove I (P := ⟨Q.1, y⟩) (Q := ⟨R.1, hfin.toFinset⟩) hQ hstep.2 hm
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hR.1, heq.trans I hR.2⟩

end FurtherNotions.LinkKnotFloer

end
