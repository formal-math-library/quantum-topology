import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.Proofs.Monotone
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Handles

/-!
# Monotonicity from single knots

The inputs of the bound for negative definite fillings that concern single knots give the
monotonicity of correction terms which invariance under rational homology cobordism asks for.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.isMonotone_of_knots`: monotonicity
  over the integers. -/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

/-- **Monotonicity from single knots.**  `ord` stands for the order of the first homology. -/
theorem isMonotone_of_knots (ord : BordismB.ClosedOrientedManifold 3 → ℕ)
    (hrev : ∀ M, ord M.reverse = ord M)
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃ d, integralCorrectionTerms M t d)
    (hup : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
        Raises integralCorrectionTerms W.upsideDown → Raises integralCorrectionTerms W)
    (hrise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M < ord N →
        Raises integralCorrectionTerms W)
    (hkeep : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord N = ord M →
      ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
        (U₂ : BordismB M' N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
        (Raises integralCorrectionTerms U → Raises integralCorrectionTerms W) ∧
        HasSpinCuts U₁ U₂ U ∧
        IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧ ord M' ≠ ord M ∧
        IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧ ord N ≠ ord M')
    (honeTwo : (∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
        IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) →
          Raises integralCorrectionTerms W) →
      ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
        IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} →
          Raises integralCorrectionTerms W) :
    IsMonotone := fun _ _ W hM hN _ hH₁ hb _ _ _ hin hout _ _ hd hd' =>
  le_of_raises (δ := integralCorrectionTerms)
    (raises_of_subsingleton (raises_oneTwo ord hrev hdef hup hrise hkeep honeTwo)
      (raises_twoThree ord hrev hdef hup hrise hkeep honeTwo) hdef W hM hN hb)
    hM hN hb hin hout hd hd'

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance
