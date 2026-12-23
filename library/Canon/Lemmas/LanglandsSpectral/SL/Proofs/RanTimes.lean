import Canon.Bridge.Proofs.DerivedGeometry.RanFullyFaithful
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TimesContractible

/-!
# Contractibility of the Ran space over any base

For a separated, quasi-compact, geometrically connected scheme `X` of finite type over a field of
characteristic zero, pullback of sheaves along `W × Ran(X) ⟶ W` is fully faithful for every
prestack `W` (Gaitsgory, *Contractibility of the space of rational maps*, the Ran space).

## Main results

* `LanglandsSpectral.full_and_faithful_sheafPullback_toPoint_ranSpace`
* `LanglandsSpectral.full_and_faithful_sheafPullback_prodFst_ranSpace`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open AlgebraicGeometry (IsSeparated LocallyOfFiniteType QuasiCompact GeometricallyConnected)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom]

/-- Pullback of sheaves from the point to the Ran space is fully faithful. -/
theorem full_and_faithful_sheafPullback_toPoint_ranSpace :
    (sheafPullback (toPoint (ranSpace X))).Full ∧
      (sheafPullback (toPoint (ranSpace X))).Faithful := by
  obtain ⟨a₀, ha₀⟩ := RanContractible.exists_nontrivial_ranPoint X
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have e : RanContractible.ranPoints X =
      RanContractible.resolutionReduced k ⋙ finiteSubsets (algebraPoints X) := rfl
  have h : InfinityCat.IsFullyFaithful (underlyingPullback (toPoint (ranSpace X))) :=
    RanContractible.isFullyFaithful_underlyingPullback_deRhamOfFunctor
      (finiteSubsets (algebraPoints X)) (RanContractible.hasConstantFamilies_ranPoints X) a₀
      (e ▸ RanContractible.subsingleton_cohomology_ranPoints X) ReducedPoints.isCofinal_sliceToIndex
      (fun A _ y hy => ReducedPoints.isContractible_conePoints_finiteSubsets X A hy) _
  have : Quasicategory (QCoh (point k) : SSet.{u + 1}) :=
    (isStableCategory_qcoh _).quasicategory
  have : Quasicategory (QCoh (ranSpace X) : SSet.{u + 1}) :=
    (isStableCategory_qcoh _).quasicategory
  exact ⟨full_mapHomotopyCategory_of_isFullyFaithful h.toQuasicategory,
    faithful_mapHomotopyCategory_of_isFullyFaithful h.toQuasicategory⟩

/-- **Contractibility of the Ran space over any base**: pullback of sheaves along
`W × Ran(X) ⟶ W` is fully faithful. -/
theorem full_and_faithful_sheafPullback_prodFst_ranSpace (W : Prestack k) :
    (sheafPullback (prod.fst W (ranSpace X))).Full ∧
      (sheafPullback (prod.fst W (ranSpace X))).Faithful := by
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_toPoint_ranSpace X
  exact full_and_faithful_sheafPullback_prodFst W (ranSpace X)

end LanglandsSpectral

end
