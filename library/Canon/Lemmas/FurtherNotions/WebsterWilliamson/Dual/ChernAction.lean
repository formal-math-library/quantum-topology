import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleConnecting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateTensor
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TorsionRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift

/-!
# Chern classes as natural maps

A character of the group of a quotient stack gives a line bundle. Its Chern class is a map from each
torsion complex to the Tate twist with a shift by two: the composite of the connecting maps for the
systems of roots of homogeneous units and of roots of unity.

## Main definitions

* `WebsterWilliamson.chernSequence F χ ℓ J`: the two exact sequences.
* `WebsterWilliamson.QuotientStack.Character.chernAction`: the Chern class.
-/

open CategoryTheory DerivedCategory FurtherNotions.WebsterWilliamson StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]
  (J : UnitsResolution.{0, 0} k)

variable (F) in
/-- The exact sequences of systems of roots of homogeneous units and of roots of unity. -/
def chernSequence : DoubleSequence
    ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ unitRoots F ℓ J))
    ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ lineRoots F ℓ J))
    ((groupTensor (etaleTopology S F) ℓ).obj ((Functor.const _).obj (.of ℤ ℤ)))
    ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ tateTwist k F ℓ))
    ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ constantRoots F ℓ J))
    ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ torsionRoots F ℓ J)) where
  α := (groupTensor _ ℓ).map (Functor.whiskerLeft _ (unitRootsι F ℓ J))
  β := (groupTensor _ ℓ).map (Functor.whiskerLeft _ (rootDegree F ℓ J))
  w N := (shortExact_lineRoots ℓ J χ N).choose
  h N := (shortExact_lineRoots ℓ J χ N).choose_spec
  α' := (groupTensor _ ℓ).map (Functor.whiskerLeft _ (constantRootsι F ℓ J))
  β' := (groupTensor _ ℓ).map (Functor.whiskerLeft _ (constantRootsπ F ℓ J))
  w' N := (shortExact_constantRoots ℓ J χ N).choose
  h' N := (shortExact_constantRoots ℓ J χ N).choose_spec
  γ := (groupTensor _ ℓ).map (Functor.whiskerLeft _ (torsionRootsι F ℓ J))

/-- The Chern class as a natural map of torsion complexes. -/
def QuotientStack.Character.chernAction {N : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N) :
    N ⟶ ((unitTwist S F (twistUnit k ℓ 1)).mapDerivedPlus.obj N)⟦(2 : ℤ)⟧ :=
  haveI : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app N) :=
    isIso_torsionRoots J χ hN
  (NatIso.mapDerivedPlus (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose ≪≫
      Functor.mapDerivedPlusId _).inv.app N ≫
    doubleConnecting (chernSequence F χ ℓ J) N ≫
      ((NatTrans.mapDerivedPlus (-(exists_tateTwist_hom F χ ℓ).choose)).app N)⟦(2 : ℤ)⟧'

end WebsterWilliamson
