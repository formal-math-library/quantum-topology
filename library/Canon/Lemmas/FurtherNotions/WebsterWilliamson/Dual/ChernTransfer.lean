import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernAction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateShift

/-!
# Chern classes and exact functors

The Chern class of a character is natural for maps of torsion complexes. Exact functors that respect
tensor products with presheaves of groups and Tate twists respect it.

## Main results

* `WebsterWilliamson.QuotientStack.Character.chernAction_naturality`: maps of complexes.
* `WebsterWilliamson.map_chernAction`: exact functors.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson
open FurtherNotions.WebsterWilliamson StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]
  (J : UnitsResolution.{0, 0} k)

/-- The Chern class is natural. -/
theorem QuotientStack.Character.chernAction_naturality {N N' : WeilComplex S F ℓ} (f : N ⟶ N')
    (hN : IsLevelTorsion ℓ N) (hN' : IsLevelTorsion ℓ N') :
    f ≫ χ.chernAction ℓ J hN' = χ.chernAction ℓ J hN ≫ (tateShift F S ℓ).map f := by
  have : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app N) :=
    isIso_torsionRoots J χ hN
  have : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app N') :=
    isIso_torsionRoots J χ hN'
  exact doubleClass_naturality (chernSequence F χ ℓ J) _ _ f

section Transfer

variable {T : QuotientStack k} {χ} {χ' : Character T}
  {H : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) ⥤
    Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (ε : ∀ M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ,
    (groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ M) ⋙ H ≅
      H ⋙ (groupTensor (etaleTopology T F) ℓ).obj ((χ'.lineCharts F).op ⋙ M))
  (hε : ∀ {M M' : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} (f : M ⟶ M') N,
    H.map (((groupTensor _ ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op f)).app N) ≫
        (ε M').hom.app N = (ε M).hom.app N ≫
      ((groupTensor _ ℓ).map (Functor.whiskerLeft (χ'.lineCharts F).op f)).app (H.obj N))
  (hu : ∀ N, H.map ((exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose.hom.app N) =
    (ε ((Functor.const _).obj (.of ℤ ℤ))).hom.app N ≫
      (exists_groupTensor_const_iso (etaleTopology T F) ℓ).choose.hom.app (H.obj N))
  (κ : unitTwist S F (twistUnit k ℓ 1) ⋙ H ≅ H ⋙ unitTwist T F (twistUnit k ℓ 1))
  (hκ : ∀ N, H.map ((exists_tateTwist_hom F χ ℓ).choose.app N) ≫ κ.hom.app N =
    (ε (tateTwist k F ℓ)).hom.app N ≫ (exists_tateTwist_hom F χ' ℓ).choose.app (H.obj N))

include hε hu hκ

/-- Exact functors that are compatible with tensor products respect the Chern class. -/
theorem map_chernAction {N : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (hN : IsLevelTorsion ℓ N) (hN' : IsLevelTorsion ℓ (H.mapDerivedPlus.obj N))
    {s : tateShift F S ℓ ⋙ H.mapDerivedPlus ≅ H.mapDerivedPlus ⋙ tateShift F T ℓ}
    (hs : s = doubleShiftIso (A := Sheaf (etaleTopology S F) _)
      (B := Sheaf (etaleTopology T F) _) κ) :
    H.mapDerivedPlus.map (χ.chernAction ℓ J hN) ≫ s.hom.app N = χ'.chernAction ℓ J hN' := by
  subst hs
  have : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app N) :=
    isIso_torsionRoots J χ hN
  have : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ' ℓ J).γ).app
    (H.mapDerivedPlus.obj N)) := isIso_torsionRoots J χ' hN'
  exact map_doubleClass (chernSequence F χ ℓ J) _ _ (chernSequence F χ' ℓ J) _ _
    (ε (unitRoots F ℓ J)) (ε (lineRoots F ℓ J)) (ε ((Functor.const _).obj (.of ℤ ℤ)))
    (ε (tateTwist k F ℓ)) (ε (constantRoots F ℓ J)) (ε (torsionRoots F ℓ J)) κ (hε _) (hε _) (hε _)
    (hε _) (hε _) hu (fun X ↦ by
      have h := congrArg (-·) (hκ X)
      rwa [← Preadditive.neg_comp, ← Functor.map_neg, ← Preadditive.comp_neg] at h) N

end Transfer

end WebsterWilliamson
