import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClosedPoint
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence

/-!
# The closed point of a product with a derived point

The slice under the point of a derived point is equivalent to the point, so the closed point of a
prestack `W` over the derived point `O` that is the product of `O` and a prestack `Y` is
equivalent to `Y`.

See more: Lurie, *Higher Topos Theory*, Proposition 3.3.1.3.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.isEquivalence_points_closedPoint`;
* `LanglandsSpectral.RankOne.DerivedPoint.isEquivalence_closedPoint_prod`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral.RankOne

noncomputable section

namespace LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

/-- The slice under the point is trivially fibred over the algebras. -/
theorem rlp_monomorphisms_base_proj :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp D.base.proj := by
  have := animatedAlgebras.quasicategory k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have h : InfinityCat.IsEquivalence D.base.proj := by
    have h := isEquivalence_points_pointSlice O D.point D.initial_proj
    have he : Hom.points (pointSlice.toBase O D.point ≫ toPoint O) = D.base.proj :=
      (Category.comp_id _).symm.trans (Hom.points_proj (pointSlice.toBase O D.point ≫ toPoint O))
    exact Eq.mp (congrArg InfinityCat.IsEquivalence he) h
  exact pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver D.base.property hid
    (h.isEquivalenceOver (leftFibrations.isCoCartesianFibration D.base.property)
      (leftFibrations.isCoCartesianFibration hid) (Category.comp_id _))

/-- **The closed point of a product with a derived point is the other factor.** -/
theorem isEquivalence_points_closedPoint {W Y : Prestack k} (v : W ⟶ O) (j : W ⟶ Y)
    (hsq : IsPullback (Hom.points v) (Hom.points j) O.proj Y.proj) :
    InfinityCat.IsEquivalence (Hom.points (D.incl v ≫ j)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (D.closedPoint v).property
  have := quasicategory_of_leftFibrations Y.property
  have hbase : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points D.baseIncl ≫ O.proj) := by
    rw [Hom.points_proj]
    exact D.rlp_monomorphisms_base_proj
  have h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (D.incl v ≫ j)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      ((D.isPullback v).paste_vert hsq) hbase
  exact isEquivalence_of_trivialFibration _ fun n =>
    h _ (MorphismProperty.monomorphisms.infer_property _)

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The points of a product of prestacks are the pullback of the points of the factors. -/
theorem isPullback_points_prod (X Y : Prestack k) :
    IsPullback (Hom.points (Prestack.prod.fst X Y)) (Hom.points (Prestack.prod.snd X Y)) X.proj
        Y.proj :=
  IsPullback.of_hasPullback X.proj Y.proj

/-- Pullback to the closed point of `O × Y` from `Y` is an equivalence. -/
theorem isEquivalence_closedPoint_prod (Y : Prestack k) :
    (pullbackColourMap hm (D.incl (Prestack.prod.fst O Y) ≫ Prestack.prod.snd O Y)).IsEquivalence :=
  isEquivalence_pullbackColourMap hm _
    (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y))

end LanglandsSpectral.RankOne.DerivedPoint

end
