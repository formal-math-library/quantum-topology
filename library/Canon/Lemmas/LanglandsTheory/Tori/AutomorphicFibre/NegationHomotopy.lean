import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.AltSliceConservative

/-!
# Negation and homotopic maps

A sheaf is negated by a loop if it is negated by the image of the loop under a map homotopic to
the identity over the animated algebras, since its pullbacks along the two maps are equivalent.

## Main results

* `LanglandsTheory.NegationHomotopy.isNegatedBy_underlyingPullback`
* `LanglandsTheory.NegationHomotopy.isNegatedBy_of_homotopy`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry

namespace LanglandsTheory.NegationHomotopy

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k}

/-- A pulled back sheaf is negated by a loop exactly when the sheaf is by the image of the
loop. -/
theorem isNegatedBy_underlyingPullback (f : Y ⟶ Z)
    (F : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    Prestack.IsNegatedBy Y ((Prestack.underlyingPullback f).app _ F) e ↔
      Prestack.IsNegatedBy Z F ((Prestack.dgPointsMap f).app _ e) := by
  have hs : Prestack.sectionMap Y ((Prestack.underlyingPullback f).app _ F) =
      Prestack.dgPointsMap f ≫ Prestack.sectionMap Z F := by
    unfold Prestack.sectionMap
    rfl
  have hd : (Prestack.dgPointsMap f).app _ ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 e) =
      (Prestack.dgPoints Z : SSet.{u + 1}).δ 1 ((Prestack.dgPointsMap f).app _ e) :=
    NatTrans.naturality_apply (Prestack.dgPointsMap f) (SimplexCategory.δ 1).op e
  have ha : (Prestack.dgPoints.algebra Z).app _
      ((Prestack.dgPoints Z : SSet.{u + 1}).δ 1 ((Prestack.dgPointsMap f).app _ e)) =
      (Prestack.dgPoints.algebra Y).app _ ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 e) :=
    (congrArg ((Prestack.dgPoints.algebra Z).app _) hd.symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra f) _) _)
  unfold Prestack.IsNegatedBy
  rw [hs]
  exact Iff.of_eq ((congrArg₂ (fun r v => Prestack.IsNegationEdge r v _) ha.symm
    (congrArg ((Prestack.sectionMap Z F).app _) hd)).trans rfl)

/-- **Negation along a map homotopic to the identity.** -/
theorem isNegatedBy_of_homotopy (f : Y ⟶ Y) (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) (h₀ : ι₀ ≫ h = Prestack.Hom.points (𝟙 Y))
    (h₁ : ι₁ ≫ h = Prestack.Hom.points f) (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌}
    (he : (Prestack.dgPoints Y : SSet.{u + 1}).δ 0 e = (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 e)
    (hg : Prestack.IsNegatedBy Y F ((Prestack.dgPointsMap f).app _ e)) :
    Prestack.IsNegatedBy Y F e := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (Prestack.qcohProj Y) :=
    ((isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections
      (Prestack.dgPoints.algebra Y)).isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Y) _
  let T := Prestack.pullbackHomotopy h hh
  obtain ⟨I⟩ := (Prestack.isInvertibleTransformation_pullbackHomotopy
    (isCoCartesianFamily_moduleFamilyProj k) h hh F).nonempty_invStruct
  have v₀ : ι₀ ≫ T = Prestack.underlyingPullback (𝟙 Y) :=
    Prestack.lift_const_pullbackHomotopy _ _ hh _ h₀
  have v₁ : ι₁ ≫ T = Prestack.underlyingPullback f :=
    Prestack.lift_const_pullbackHomotopy _ _ hh _ h₁
  have e₀ := (δ_one_component T F).trans
    (congrArg (fun m : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ _ => m.app _ F) v₀)
  have e₁ := (δ_zero_component T F).trans
    (congrArg (fun m : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ _ => m.app _ F) v₁)
  have k₂ := Prestack.IsNegatedBy.of_isInvertibleEdge (I.inv.ofEq e₁ e₀)
    ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩ he
    ((isNegatedBy_underlyingPullback f F e).2 hg)
  have k₃ := (isNegatedBy_underlyingPullback (𝟙 Y) F e).1 k₂
  rwa [Prestack.dgPointsMap_id, NatTrans.id_app, ConcreteCategory.id_apply] at k₃

end LanglandsTheory.NegationHomotopy

end
