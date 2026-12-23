/-
The non-negative domains on the models of a stabilisation, for any number of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ShiftedDomainBound
import Canon.Lemmas.FloerAnalysis.Stab.ModelClasses
import Mathlib.Order.CompletePartialOrder

/-!
# Non-negative domains on the models

In an admissible diagram the non-negative domains between two generators with given multiplicities
at all the basepoints are finitely many.  The domain of a class of the model of a stabilisation is
that of a class of the diagram with a constant added, so one bound serves the non-negative domains
of all models with given multiplicities at the basepoints, whatever the coordinate, and the old
points in the region of a basepoint keep its multiplicity.

## Main results

* `FloerAnalysis.Stab.exists_nonneg_multiplicity_bound`: both statements.
-/

open Set Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

variable {D : PointedDiagram}

/-- **Non-negative domains on the models.**  In an admissible diagram two generators and the
multiplicities at the basepoints bound the non-negative domains of all classes of all models, and
the old points of the region of a basepoint have its multiplicity. -/
theorem exists_nonneg_multiplicity_bound (hadm : D.IsAdmissible) (x y : D.Generator)
    (n : Fin D.k → ℤ) :
    ∃ M : ℕ, ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
      (g : (modelDiagram D c hc hdis).Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ g →
      (∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper), 0 ≤ g q) →
      (∀ i, g (oldMap c (D.w i)) = n i) →
      (∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper), g q ≤ (M : ℤ)) ∧
        ∀ i, ∀ p ∈ (oldMap c).source,
          p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i) →
          g (oldMap c p) = n i := by
  obtain ⟨L, hL⟩ := D.exists_shifted_domain_bound hadm x y n
  refine ⟨L, fun c hc hdis ψ g hgd hg0 hgw => ?_⟩
  obtain ⟨φ₁, f₁, m₁, hf₁, hold, hnew⟩ := exists_class_of_model (x := x) (y := y) hgd
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hcoord : ∀ p ∈ (c.coord 0).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun p hp h =>
    (circles_subset (hc := hc) (hdis := hdis) h).2 hp
  have hreg : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
        f₁ q = f₁ p := fun p hp q hq => hf₁.eq_of_mem_connectedComponentIn
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hp hq
  -- an old point of the coordinate disc shows the value there
  obtain ⟨hp₀, hp₀c⟩ := neckPoint_mem (c := c) (hc := hc)
  have hold' : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ p' ∈ (oldPiece c).source,
      p' ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f₁ p' = f₁ p := fun p hp => by
    by_cases h : p ∈ (c.coord 0).source
    · exact ⟨_, hp₀, hcoord _ hp₀c,
        (eq_point_of_mem_coord (hc := hc) (hdis := hdis) hreg hp₀c).trans
          (eq_point_of_mem_coord (hc := hc) (hdis := hdis) hreg h).symm⟩
    · exact ⟨p, mem_oldPiece_source c hc h, hp, rfl⟩
  have hnn : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f₁ p + m₁ := fun p hp => by
    obtain ⟨p', hs, ho, he⟩ := hold' p hp
    rw [← he, ← hold p' (oldPiece_source_subset c hs) ho]
    exact hg0 _ ((oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hs).2 ho)
  have hw₁ : ∀ i, f₁ (D.w i) + m₁ = n i := fun i =>
    (hold _ (oldPiece_source_subset c (mem_oldPiece_source c hc (hw i))) (D.w_notMem i)).symm.trans
      (hgw i)
  have hbound : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f₁ p + m₁ ≤ (L : ℤ) :=
    hL φ₁ f₁ m₁ hf₁ hnn hw₁
  refine ⟨fun q hq => ?_, fun i p hp hpi => ?_⟩
  · rcases mem_oldMap_target_or c q with h | h
    · have hps := (oldMap c).map_target h
      have hpq : oldMap c ((oldMap c).symm q) = q := (oldMap c).right_inv h
      have hpc : (oldMap c).symm q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
        by_cases hc' : (oldMap c).symm q ∈ (c.coord 0).source
        · exact hcoord _ hc'
        · exact (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
            (mem_oldPiece_source c hc hc')).1 (hpq.symm ▸ hq)
      rw [← hpq, hold _ hps hpc]
      exact hbound _ hpc
    · have hts := (newMap c).map_target h
      have htq : newMap c ((newMap c).symm q) = q := (newMap c).right_inv h
      have htc : (newMap c).symm q ∉ range torusLower ∪ range torusUpper := fun h' => by
        have h2 : q ∈ modelOff D c := hq
        rw [modelOff_eq] at h2
        exact h2 (Or.inr ⟨_, h', htq⟩)
      rw [← htq, hnew _ hts htc]
      exact hbound _ (hcoord _ (c.point_mem 0))
  · have hpc : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
      connectedComponentIn_subset _ _ hpi
    rw [hold p hp hpc, hreg _ (D.w_notMem i) p hpi]
    exact hw₁ i

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
