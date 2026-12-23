import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.SingleKnots
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Triangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Value
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightClasses

/-!
# The bound from single knots

The invariance of Floer homology matches the steps between stages, the towers over the field
with two elements give rational towers, a knot that enlarges the order of the
first homology has windows of turns, one that keeps it is two knots that change it, and very
negative twists of a tube have traces that attain.  With them the bound follows from an absolute
grading alone.  The Poincaré sphere has the value `2` by its `E₈` filling and the classes of the
trace of `-8` surgery on the unknot.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.correctionTerm_bound_of_knots`: the
  statement, given an absolute grading. -/

open scoped Manifold ContDiff

open AlgebraicTopology HeegaardFloer FloerAnalysis FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **The bound from single knots**: all inputs but the existence of an absolute grading are
proved. -/
theorem correctionTerm_bound_of_knots
    (hdef : ∃ deg, IsAbsoluteGrading deg) :
    (∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
        (oX : Manifold.Orientation (𝓡∂ 4) X) (j : Y → X),
        ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j → o.IsBoundary j oX → IsNegativeDefinite oX →
        ∀ s : SpinCStructure oX, RestrictsTo o j s t →
          IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2 ∧
          (∃! d, IsCorrectionTerm o t d) ∧ (∃! d, IsCorrectionTermModTwo o t d) ∧
          (∃! q, IsChernSquare oX s q) ∧
            ∀ d q, IsCorrectionTerm o t d ∨ IsCorrectionTermModTwo o t d →
              IsChernSquare oX s q →
                q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d) ∧
    ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        ∀ d, (IsCorrectionTerm o t d ↔ d = 2) ∧ (IsCorrectionTermModTwo o t d ↔ d = 2) := by
  obtain ⟨hZ, h2⟩ := knotInputs_of_grading hdef
  exact correctionTerm_bound_of_inputs (fun _ => rfl) (fun _ => rfl) hZ h2
    (Poincare.correctionTerm_poincare_iff hZ h2
      (fun _ hN _ _ hd => integralCorrectionTerms_reverse hasRationalTowers
        (fun o _ => haveMatchedHomologies_plus_of_step o) MirrorDegree.haveInfinityTowers hN hd)
      (fun _ hN _ _ hd =>
        MirrorDegree.isCorrectionTermModTwo_neg MirrorDegree.haveInfinityTowers hN hd)
      (fun _ => @Poincare.isRationalHomologySphere_and_hasFillingAtLeast_eight _)
      (Poincare.exists_eight_comparison hdef
        (fun _ hM => hasIntegralTowers_of_steps hasRationalTowers
          (fun o _ => haveMatchedHomologies_plus_of_step o) hM)
        hZ.existsUnique h2.existsUnique fun N hN _ h => by
          obtain ⟨W, hW, h1, hu⟩ :=
            PoincareFilling.exists_negativeUnknot_classes hN (by norm_num : (-8 : ℤ) < 0) h
          refine ⟨W, hW, h1, fun u => ?_⟩
          obtain ⟨s, t₀, q, hs, hs', hq, hle⟩ := hu u
          exact ⟨s, t₀, q, hs, hs', hq, by push_cast at hle; linarith⟩))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
