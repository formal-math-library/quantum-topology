import Canon.InfinityCat.AlgebraObjects
import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.FurtherNotions.CompositeChains.Proofs.RelativeTensor

/-!
# Composite algebras of bimodules of complexes

A symmetric monoidal infinity-category whose tensor product preserves colimits of simplicial
objects in each variable has good relative tensor products.  An example are the complexes of
modules over an algebra over the rational numbers: there every pair of bimodules `M` and `N` over a
common algebra `B` extends to a composite algebra over the objects over `[2]`, whose value at
`(0, 2)` is the relative tensor product of `M` and `N` over `B`.

## Main results

* `FurtherNotions.CompositeChains.hasGoodRelativeTensorProducts_associativeMonoidal`
* `FurtherNotions.CompositeChains.exists_isComposite_complexes`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat DerivedGeometry
open Checks.OperadicExtension (longMorphism)

namespace FurtherNotions.CompositeChains

/-- A symmetric monoidal infinity-category compatible with colimits of simplicial objects has good
relative tensor products. -/
theorem hasGoodRelativeTensorProducts_associativeMonoidal {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q)
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    HasGoodRelativeTensorProducts (associativeMonoidal q) :=
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  hasGoodRelativeTensorProducts_of_isCompatible sq hq
    (fun e => (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hq.isCoCartesianFibration sq e).2) h

/-- **Bimodules of complexes**: every pair of bimodules of complexes over a common algebra extends
to a composite algebra, whose value at `(0, 2)` is the relative tensor product of the pair. -/
theorem exists_isComposite_complexes {k : Type u} [CommRing k] [Algebra ℚ k]
    {A : NDelta.cellOver.{u + 1} DeltaN.two ⟶ associativeMonoidalTotal (vectProj k)}
    (hA : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal (vectProj k)) A) :
    ∃ (M : NDelta.over.{u + 1} DeltaN.two ⟶ associativeMonoidalTotal (vectProj k))
      (x : (deltaUnderlying 1 (associativeMonoidal (vectProj k)) : SSet.{u + 1}) _⦋0⦌),
      nerveMap (DeltaN.cellular.{u + 1} DeltaN.two).ι.op ≫ M = A ∧
        DeltaAlg.IsComposite (associativeMonoidal (vectProj k)) DeltaN.two M ∧
          M.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk longMorphism.{u + 1}))) = x.1 ∧
            IsRelativeTensorProduct (associativeMonoidal (vectProj k)) A x :=
  exists_isComposite (hasGoodRelativeTensorProducts_associativeMonoidal
    (isSymmetricMonoidal_modProj _)
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj _ _
      (small_NDelta_obj 1))) hA

end FurtherNotions.CompositeChains
