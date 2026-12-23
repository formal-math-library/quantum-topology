import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLocality
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TensorCones
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TensorSplit

/-!
# Local systems on a chart are local along cones

For a separated scheme of finite type over a field of characteristic zero, maps out of its de Rham
prestack into a left fibration `W` are local along a cone of dg algebras as soon as `W` is local
along the tensor products of the cone with the algebras of finite type.

## Main results

* `LanglandsStatement.isLocalAlong_mappingFibration_schemeDeRham`
* `LanglandsStatement.isLocalAlong_postnikov_mappingFibration_schemeDeRham`: the Postnikov towers
  and the squares of their stages.
* `LanglandsStatement.isPostnikovLocal_mappingFibration_schemeDeRham`: Postnikov locality passes
  to maps out of the de Rham prestack.
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry InfinityCat Limits

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps out of the de Rham prestack of a scheme are local along a cone when their values are
along its tensor products with the algebras of finite type.** -/
theorem isLocalAlong_mappingFibration_schemeDeRham
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {J : Type} [SmallCategory J]
    {F : J ⥤ CommDGAlgCat.{u} k} (c : Cone F) {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom)
    (hc : ∀ B : RanContractible.Algebras k, SSet.IsLocalAlong (tensorConeInclusion c B) W) :
    SSet.IsLocalAlong (coneInclusion c) (mappingFibration (schemeDeRham X).obj W) :=
  Prestack.isLocalAlong_mappingFibration_of_tensor c (schemeDeRham X) hT hW
    (fun _ hV ↦ isLocalAlong_dgPoints_schemeDeRham X hV) hc

/-- **Local systems on a scheme are local along Postnikov towers when their values are.** If `W`
is local along the cones of the Postnikov towers of semifree algebras and the squares of their
stages, so are the maps out of the de Rham prestack of the scheme into `W`. -/
theorem isLocalAlong_postnikov_mappingFibration_schemeDeRham
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (hl : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) W ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) W)
    (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A) :
    SSet.IsLocalAlong (coneInclusion (postnikovCone hA))
        (mappingFibration (schemeDeRham X).obj W) ∧
      ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone)
        (mappingFibration (schemeDeRham X).obj W) :=
  ⟨isLocalAlong_mappingFibration_schemeDeRham hT X _ hW fun B =>
      isLocalAlong_tensorConeInclusion_postnikovCone hW hT hA hs B
        fun A' hA' hs' => (hl A' hA' hs').1,
    fun n => isLocalAlong_mappingFibration_schemeDeRham hT X _ hW fun B =>
      isLocalAlong_tensorConeInclusion_squareCone hW hT hA hs B n
        fun A' hA' hs' => (hl A' hA' hs').2 n⟩

/-- **Local systems on a scheme with values in a Postnikov local left fibration form one.** -/
theorem isPostnikovLocal_mappingFibration_schemeDeRham
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (h : IsPostnikovLocal W) : IsPostnikovLocal (mappingFibration (schemeDeRham X).obj W) where
  tower := isLocalAlong_postnikov_mappingFibration_schemeDeRham hT X hW h.tower
  split T _ _ N _ _ _ _ _ _ m :=
    isLocalAlong_mappingFibration_schemeDeRham hT X _ hW fun B =>
      isLocalAlong_tensorConeInclusion_splitSquare hW hT T N m B h.split

end LanglandsStatement

end
