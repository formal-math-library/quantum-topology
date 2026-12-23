import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.KnotInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Bound
import Canon.Manifold3.Brieskorn

/-!
# The bound over both coefficients

The statement on negative definite fillings asks the same inequality of the correction term with
integer coefficients and of the one over the field with two elements.  Each follows from the same
reduction, applied to that correction term.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.correctionTerm_bound_of_inputs`: the
  statement from its inputs. -/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The bound for a relation with these properties. -/
theorem KnotInputs.chernSquare_add_le {P : CorrectionTermFamily}
    {ord : BordismB.ClosedOrientedManifold 3 → ℕ} (h : KnotInputs P ord)
    (hrev : ∀ M, ord M.reverse = ord M)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X} (hj : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} (hs : RestrictsTo o j s t) {d q : ℚ}
    (hd : P ⟨Y, o⟩ t d) (hq : IsChernSquare oX s q) :
    q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
  exact NegativeDefinite.chernSquare_add_le ord hrev (fun M t hM => (h.existsUnique M t hM).exists)
    h.upsideDown h.rise h.keep h.oneTwo h.sphere hY hj hX hs hd hq

/-- **The statement from its inputs.** -/
theorem correctionTerm_bound_of_inputs {ord ord' : BordismB.ClosedOrientedManifold 3 → ℕ}
    (hrev : ∀ M, ord M.reverse = ord M) (hrev' : ∀ M, ord' M.reverse = ord' M)
    (hZ : KnotInputs integralCorrectionTerms ord) (h2 : KnotInputs modTwoCorrectionTerms ord')
    (hvalue : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        ∀ d, (IsCorrectionTerm o t d ↔ d = 2) ∧ (IsCorrectionTermModTwo o t d ↔ d = 2)) :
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
  refine ⟨?_, hvalue⟩
  intro Y _ _ _ _ _ _ o t hY X _ _ _ _ _ _ oX j _ hj hX s hs
  refine ⟨(existsUnique_isChernSquare_of_isBoundary hY hj hX s).1, hZ.existsUnique ⟨Y, o⟩ t hY,
    h2.existsUnique ⟨Y, o⟩ t hY, (existsUnique_isChernSquare_of_isBoundary hY hj hX s).2, ?_⟩
  rintro d q (hd | hd) hq
  · exact hZ.chernSquare_add_le hrev hY hj hX hs hd hq
  · exact h2.chernSquare_add_le hrev' hY hj hX hs hd hq

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
