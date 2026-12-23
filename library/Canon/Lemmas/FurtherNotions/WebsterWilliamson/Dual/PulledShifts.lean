import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernShift
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernTransfer
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledActions

/-!
# Products with Chern classes and shifts

The products with Chern classes on the inverse image of a torsion complex are compatible with
shifts.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_shift_pulledAction`: the products for a shifted complex.
-/

open CategoryTheory StatementNotions.EtaleCohomology WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {S T : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {φ : Map T S} (hφ : φ.IsSmooth) (J : UnitsResolution.{0, 0} k) {K K' : WeilComplex S F ℓ}
  (hK : IsLevelTorsion ℓ K) (τ : (tateShift F S ℓ).obj K ≅ K')

/-- The products are compatible with shifts. -/
theorem exists_shift_pulledAction (n : ℤ) (hn : IsLevelTorsion ℓ (K⟦n⟧)) :
    ∃ σ : (tateShift F S ℓ).obj (K⟦n⟧) ≅ K'⟦n⟧, ∀ χ : Character T,
      (pulledAction hφ J hK τ χ)⟦n⟧' ≫
          ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.commShiftIso n).inv.app K' =
        ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.commShiftIso n).inv.app K ≫
          pulledAction hφ J hn σ χ :=
  ⟨doubleShiftComm _ n K ≪≫ (shiftFunctor _ n).mapIso τ, fun χ ↦
    shift_twistedClass (unitTwistPullIso F ℓ hφ _) n
      (χ.chernAction_naturality ℓ J _ ((hK.inverseImage hφ).shift n) (hn.inverseImage hφ))
      (χ.chernAction_shift ℓ J (hK.inverseImage hφ) n ((hK.inverseImage hφ).shift n)) τ.hom⟩

end FurtherNotions.WebsterWilliamson
