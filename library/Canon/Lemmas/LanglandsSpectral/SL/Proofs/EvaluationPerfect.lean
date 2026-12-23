import Canon.LanglandsStatement.SpectralLocalisation.Proofs.Continuity
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Perfect fibres of evaluation at tuples

A fibre of `ev_I : Maps(X_dR, W) × (X^I)_dR ⟶ W_{X^I}` over an affine `U` maps to
`Maps(X_dR, W) × U`.  When the local systems form a perfect Artin stack and this map is affine,
the fibre has perfect sheaves, so `ev_I^*` has a right adjoint that preserves small colimits: the
continuity input of spectral localisation.

## Main results

* `LanglandsSpectral.exists_cocontinuous_adjoint_evaluation_of_affine`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open LanglandsStatement
open scoped Cardinal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Right adjoints of evaluation preserve colimits** when the local systems are perfect and the
fibres of evaluation are affine over their products with the affines of the base. -/
theorem exists_cocontinuous_adjoint_evaluation_of_affine (I : SurjectionIndex.{u})
    (hLS : Prestack.IsPerfectArtinStack (localSystems X W))
    (haff : ∀ (U : Prestack k) (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsStronglyInitial y) →
        IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj (Prestack.prod.lift
          (Prestack.fibreProduct.snd u₀ (restrictToTuple X W (ULift.down I).carrier) ≫
            forgetTuple X W (ULift.down I).carrier)
          (Prestack.fibreProduct.fst u₀ (restrictToTuple X W (ULift.down I).carrier)))))) :
    ∃ r : (⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        ((evaluationTransformation X W).app I) :
          (⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩ :
            SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩) r) ∧
      SSet.PreservesSmallColimits.{u} r.hom :=
  LanglandsStatement.exists_cocontinuous_adjoint_evaluation X W I fun U u₀ hU =>
    qcoh_perfect_of_isAffineMorphism_pathReplacement _ (haff U u₀ hU)
      (isPerfectArtinStack_prod_of_perfect hLS
        (hU.elim fun _ hy => isPerfectArtinStack_of_isStronglyInitial hy))

end LanglandsSpectral

end
