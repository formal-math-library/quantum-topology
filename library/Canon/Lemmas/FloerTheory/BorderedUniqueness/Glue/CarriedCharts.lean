/-
Curves carried to the whole chart at the puncture of a matched surface.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves

/-!
# Curves carried to a chart

Where a match carries the curves of a diagram to curves that meet the whole chart of the second
surface as a diagram needs, the first diagram is matched to a diagram with that chart.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.exists_carriedBeta_chart`: carried β-circles.
* `FloerTheory.BorderedUniqueness.Glue.exists_carriedAlpha_chart`: carried α-curves.
-/

open scoped Manifold ContDiff Topology
open Set Function BorderedFloer
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves SurfaceMatch)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {k : ℕ} {Z : PointedMatchedCircle k} {S H : AnalyticBorderedDiagram Z}
  (e : SurfaceMatch S H)

/-- **Carried β-circles.** -/
theorem exists_carriedBeta_chart (ha : e.MatchesAlpha) (hc : e.MatchesArcs)
    (hβ : ∀ j, Disjoint (e.map '' range (S.beta j)) H.endChart.source) :
    ∃ (hg : S.genus = H.genus) (B : BetaCurves H 1) (hx : (AlphaCurves.self H).Crosses B)
      (g : SurfaceMatch S (curvesDiagram (AlphaCurves.self H) B hx)),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧ g.map = e.map ∧
      ∀ j, range (B.beta j) = e.map '' range (S.beta (Fin.cast hg.symm j)) := by
  obtain ⟨hg, r, hr, B₀, hx, -, -, -, -, hB⟩ := e.exists_carriedBeta ha hc
  refine ⟨hg, betaWiden B₀ fun j => hB j ▸ hβ _, hx,
    ⟨e.map, e.positive, e.map_puncture, e.map_end⟩, ha,
    ⟨finCongr hg, fun j => (hB (finCongr hg j)).symm⟩, hc, rfl, hB⟩

/-- **Carried α-curves.** -/
theorem exists_carriedAlpha_chart (hn : S.alphaCount = H.alphaCount) (hb : e.MatchesBeta)
    (hα : ∀ i, Disjoint (e.map '' range (S.alpha i)) H.endChart.source)
    (hc : ∀ i, e.map '' range (S.arc i) ∩ H.endChart.source =
      range (H.arc i) ∩ H.endChart.source) :
    ∃ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H))
      (g : SurfaceMatch S (curvesDiagram A (BetaCurves.self H) hx)),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧ g.map = e.map ∧
      (∀ i, range (A.alpha i) = e.map '' range (S.alpha (Fin.cast hn.symm i))) ∧
      ∀ i, range (A.arc i) = e.map '' range (S.arc i) := by
  obtain ⟨r, hr, A₀, B₀, hx, -, -, -, -, hA, hA', hB⟩ := e.exists_carried hn
  have hAr : ∀ i, range (A₀.alpha i) = e.map '' range (S.alpha (Fin.cast hn.symm i)) := fun i => by
    rw [hA, range_comp]
  have hcr : ∀ i, range (A₀.arc i) = e.map '' range (S.arc i) := fun i => by rw [hA', range_comp]
  obtain ⟨σ, hσ⟩ := hb
  set A := alphaWiden A₀ (fun i => hAr i ▸ hα _) fun i => hcr i ▸ hc i
  have hx' : A.Crosses (BetaCurves.self H) :=
    BorderedMoves.AlphaCurves.crosses_of_range_eq (A' := A.shrink hr.1 hr.2)
      (B' := (BetaCurves.self H).shrink hr.2) hr.1 hx rfl (fun _ => rfl) <| by
    have hcast : ∀ j, range (B₀.beta (finCongr (congrArg (k + ·) hn) j)) = range (H.beta (σ j)) :=
      fun j => by
        rw [hB, range_comp]
        exact hσ j
    exact (σ.surjective.range_comp (range ∘ H.beta)).symm.trans
      ((congrArg range (funext fun j => (hcast j).symm)).trans
        ((finCongr (congrArg (k + ·) hn)).surjective.range_comp (range ∘ B₀.beta)))
  exact ⟨A, hx', ⟨e.map, e.positive, e.map_puncture, e.map_end⟩,
    ⟨finCongr hn, fun i => (hAr (finCongr hn i)).symm⟩, ⟨σ, hσ⟩, fun i => (hcr i).symm, rfl, hAr,
    hcr⟩

end FloerTheory.BorderedUniqueness.Glue

end
