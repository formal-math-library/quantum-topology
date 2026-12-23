import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedRise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.KnotInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.IntegralTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.ModTwoTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.RiseInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RationalTower.Proofs.DiagramTowers

/-!
# The inputs of the bound for both coefficients

With the order of the first homology as the size of a rational homology sphere and one tower of
`HF^∞` over the field with two elements, which gives rational towers over the integers, the
correction terms over the integers and over the field with two elements have the properties from
which the bound for negative definite fillings follows, given what is said of the homology of a
rational homology sphere, that two-handles of a knot that enlarges it have windows of turns, that a
knot that keeps it is two knots that change it, and that one-handles cancel.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.knotInputs_of_knots`: the properties of
  both. -/

open scoped Manifold ContDiff

open AlgebraicTopology HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- **The properties of both correction terms.** -/
theorem knotInputs_of_knots (hdef : ∃ deg, IsAbsoluteGrading deg)
    (hmod : MirrorDegree.HaveInfinityTowers)
    (hstep : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y), Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      ∀ (t : Manifold.VectorFieldClass (𝓡 3) Y) (A B : AnalyticDiagram o),
        IsStageStep { carrier := Y, orientation := o.toOther } .plus t A B →
          HaveMatchedHomologies A B .plus t)
    (hwin : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 →
      Manifold3.firstHomologyOrder M.carrier < Manifold3.firstHomologyOrder N.carrier →
      ∀ t : Manifold.VectorFieldClass (𝓡 3) M.carrier,
        ∃ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
          (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
          (∀ (s : SpinCStructure W.orientation) t' q,
            RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
            RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
            IsChernSquare W.orientation s q → ∃ k, t' = T k ∧ (q + 1) / 4 = R k) ∧
          ∀ deg, IsAbsoluteGrading deg → ∃ C, ∀ K, HasSignedTurnWindow deg t T R C K)
    (hkeep : ∀ (δ : CorrectionTermFamily) (M N : BordismB.ClosedOrientedManifold 3)
      (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 →
      Manifold3.firstHomologyOrder N.carrier = Manifold3.firstHomologyOrder M.carrier →
      ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
        (U₂ : BordismB M' N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
        (Raises δ U → Raises δ W) ∧ HasSpinCuts U₁ U₂ U ∧
        IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧
        Manifold3.firstHomologyOrder M'.carrier ≠ Manifold3.firstHomologyOrder M.carrier ∧
        IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧
        Manifold3.firstHomologyOrder N.carrier ≠ Manifold3.firstHomologyOrder M'.carrier)
    (honeTwo : ∀ δ ∈ ({integralCorrectionTerms, modTwoCorrectionTerms} : Set CorrectionTermFamily),
      (∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
        IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises δ W) →
      ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
        IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → Raises δ W) :
    KnotInputs integralCorrectionTerms (fun M => Manifold3.firstHomologyOrder M.carrier) ∧
      KnotInputs modTwoCorrectionTerms (fun M => Manifold3.firstHomologyOrder M.carrier) := by
  have hinf : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → HasRationalTowers M.orientation t :=
    fun M t hM => RationalTower.hasRationalTowers_of_two hM fun D hg =>
      AnalyticDiagram.holdsForGenericPath_mono (hmod D t hM hg) fun J hJ => hJ.2
  have hrise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 →
      Manifold3.firstHomologyOrder M.carrier < Manifold3.firstHomologyOrder N.carrier →
      Raises integralCorrectionTerms W ∧ Raises modTwoCorrectionTerms W :=
    fun M N W hM hN hW h hlt =>
      raises_of_signedWindows hM hN (hasIntegralTowers_of_steps hinf hstep hM)
        (hasIntegralTowers_of_steps hinf hstep hN) (exists_riseInputs W hM hN hW h hlt).1 (hwin M N W hM hN hW h hlt)
  exact ⟨⟨existsUnique_integralCorrectionTerms hinf hstep hdef,
      fun _ _ _ hM hN => raises_integral_of_upsideDown_sameClass hinf hstep hmod hM hN,
      integralCorrectionTerms_sphere hinf hstep hdef,
      fun M N W hM hN hW h hlt => (hrise M N W hM hN hW h hlt).1,
      hkeep integralCorrectionTerms, honeTwo _ (Or.inl rfl)⟩,
    ⟨existsUnique_modTwoCorrectionTerms hdef,
      fun _ _ _ hM hN => raises_modTwo_of_upsideDown hmod hM hN,
      modTwoCorrectionTerms_sphere hdef,
      fun M N W hM hN hW h hlt => (hrise M N W hM hN hW h hlt).2,
      hkeep modTwoCorrectionTerms, honeTwo _ (Or.inr rfl)⟩⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
