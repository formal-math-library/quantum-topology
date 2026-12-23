/-
Diagrams with carried α-curves and the diagrams of stages.
-/
import Canon.Lemmas.FurtherProofs.BorderedGlue.Exit
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NiceIsotopy
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.TypeAInvariance

/-!
# Carried α-curves and stages

A slide of the α-curves of a diagram is followed by an isotopy off the chart at the puncture.  When
one module serves the diagrams of a stage with the α-curves before the slide and with the carried
ones, then one serves the two diagrams.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.of_isFreeSystem`: from stages to diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (AmbientIsotopy)
open FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Glue
open FurtherProofs.BorderedGlue FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **From stages to diagrams.**  When one module serves the diagrams of a stage with the α-curves
of `H` and with curves carried by an isotopy from `A`, one serves the diagram with the α-curves `A`
and `H`. -/
theorem HaveNearModule.of_isFreeSystem
    (hself : ∀ S : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible → HaveNearModule S S)
    {L C : AnalyticBorderedDiagram Z.reverse} [NeZero L.genus] (hL : L.IsAdmissible)
    {A A' : AlphaCurves H 1} (hx : A.Crosses (BetaCurves.self H)) (hH : H.IsProvinciallyAdmissible)
    (hA : (alphaDiagram A hx).IsProvinciallyAdmissible)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source))
    (hΦc : ∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i))
    (hΦα : range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha))
    {γ : Fin C.genus → Circle → Capped C H} {b : Fin H.genus → Circle → Capped C H}
    (h : IsFreeSystem γ (betaFamily C H) b) (hb : h.bordered.IsProvinciallyAdmissible)
    (h' : ∀ (B : BetaCurves H 1) (hX : A'.Crosses B),
      ∃ h' : IsFreeSystem (H := curvesDiagram A' B hX) γ b b,
        h'.bordered.IsProvinciallyAdmissible ∧ HaveNearModule h.bordered h'.bordered) :
    HaveNearModule (alphaDiagram A hx) H := by
  obtain ⟨B, hX, g, gα, gβ, gc, -, hB⟩ := exists_match_of_isotopy hx hβ Φ hΦc hΦα
  obtain ⟨h', hb', hm⟩ := h' B hX
  have hX' := isProvinciallyAdmissible_of_match g gα gβ gc hA
  obtain ⟨M, hM, -⟩ := hself _ hA
  have h₁ : HaveNearModule (alphaDiagram A hx) (curvesDiagram A' B hX) :=
    ⟨M, hM, hM.of_match g gα gβ gc⟩
  have h₂ : HaveNearModule (curvesDiagram A' B hX) h'.bordered := by
    obtain ⟨D, hD⟩ := exists_ambientIsotopy h
    have hsub : H.endChart.symm '' closedBall 0 (1 / 2) ⊆ closure H.endChart.source := by
      refine image_subset_iff.2 fun z hz => subset_closure (H.endChart.map_target ?_)
      exact mem_endChart_target H ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
    obtain ⟨E, hE⟩ := (Φ.inv.restrict hsub).exists_trans Subset.rfl D
    have hEB : ∀ j, E.map 1 '' range (B.beta j) = range (pulled b j) := fun j => by
      rw [hB, image_image, ← range_comp]
      exact congrArg range (funext fun t => (hE _).1.trans
        ((congrArg (D.map 1) (Φ.inv_map 1 _)).trans (hD j t)))
    exact (hself _ hX').of_isBetaIsotopy hL hX' hb' (isBetaIsotopy_bordered_of h' E hEB)
  have h₃ : HaveNearModule H h.bordered :=
    (hself H hH).of_isBetaIsotopy hL hH hb (isBetaIsotopy_bordered h)
  exact h₁.trans hX' (h₂.trans hb' (hm.symm.trans hb h₃.symm))

end FurtherProofs.BorderedInvariance
