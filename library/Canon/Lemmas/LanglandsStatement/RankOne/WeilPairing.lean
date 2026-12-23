import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsTheory.PoincareCharacterisation

/-!
# Poincaré bundles and the Weil pairing

A Poincaré bundle pairs a local system of rank one with a line bundle on the curve.  The connection
of the local system does not matter for the result: as in the Weil pairing of two line bundles, it is
made of the fibres of one of them at the points of a divisor of the other.

## Main definitions

* `LanglandsStatement.fibreAt L s Y`: the fibres at a point `Y` of a family `s` of local systems.

## Main results

* `LanglandsStatement.HasPoincareLaws.isTensorOf_familyValue_twist`: the value at `M(x)` is the
  tensor product of the value at `M` and the fibre at `x`.
* `LanglandsStatement.HasPoincareLaws.nonempty_iso_familyValue_of_fibreAt`: the values depend on the
  fibres alone.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
open ClassicalLanglands LanglandsStatement.RankOne LanglandsTheory.Poincare

namespace LanglandsStatement

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌} {W : Prestack k}

/-- The fibres at a point `Y` of `X` of the local systems in a family `s`: the pullback of the sheaf
`L` on the target. -/
def fibreAt (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (s : W ⟶ localSystems X Z)
    (Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (Prestack.prod.lift s (constantMap W Y : W ⟶ schemeDeRham X) ≫
    (ObjectProperty.homMk (universalLocalSystem X Z) :
      Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z))).app (op ⦋0⦌) L

/-- **Twisting by a point**: the value of a Poincaré bundle at `M(x)` is the tensor product of its
value at `M` and the fibre of the local system at `x`. -/
theorem HasPoincareLaws.isTensorOf_familyValue_twist (hP : HasPoincareLaws L a m P)
    (s : W ⟶ localSystems X Z)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    (Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) :
    IsTensorOf (Prestack.qcohProj W)
      ![(familyValue s P (constantMap W F)).1, (fibreAt L s Y).1]
      (familyValue s P (constantMap W ((ClassicalPrestack.prodLift F (Y.comp a)).comp m))).1 := by
  have := quasicategory_dgAlgebra k
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩
  refine (isTensorOf_pair_iff (C := C)).2 (Quotient.exact (s := isIsomorphicSetoid _) ?_)
  exact (familyClass_constantMap_mul hP hW s F (Y.comp a)).trans
    ((congrArg (familyClass hW s P (constantMap W F) * ·)
      (familyClass_constantMap_abelJacobi hP hW s Y)).trans (Skeleton.toSkeleton_tensorObj _ _).symm)

/-- **The values of a Poincaré bundle on a curve depend on the fibres of the local systems alone**,
so not on their connections. -/
theorem HasPoincareLaws.nonempty_iso_familyValue_of_fibreAt [IsAlgClosed k]
    [IsSmoothProjectiveCurve X.hom] (hP : HasPoincareLaws L a m P) (ha : HasPointValues a)
    (hm : HasTensorValues m) (s s' : W ⟶ localSystems X Z)
    (h : ∀ Y, Nonempty (hoObj (fibreAt L s Y) ≅ hoObj (fibreAt L s' Y)))
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    Nonempty (hoObj (familyValue s P (constantMap W F)) ≅
      hoObj (familyValue s' P (constantMap W F))) := by
  have := quasicategory_dgAlgebra k
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩
  let v (s : W ⟶ localSystems X Z)
      (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory) :=
    ((hP.1.pullback (Prestack.prod.lift s (constantMap W F))).isUnit_toSkeleton hW).unit
  obtain ⟨M, hM, hFM⟩ := Scheme.LineClass.mk_surjective
    (pointBundleClass (F.obj (groundObject k)) (F.w_obj _))
  obtain ⟨D⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ev, hev, -⟩ := exists_hasLineDegree_iff D
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom
  have hmul : ∀ s G G', v s ((ClassicalPrestack.prodLift G G').comp m) = v s G * v s G' :=
    fun s G G' => Units.ext (familyClass_constantMap_mul hP hW s G G')
  have hpt : ∀ Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory, v s (Y.comp a) / v s' (Y.comp a) = 1 := fun Y =>
    div_eq_one.2 (Units.ext ((familyClass_constantMap_abelJacobi hP hW s Y).trans
      ((Quotient.sound ⟨(underlyingToColours C).mapIso (h Y).some⟩ :
        toSkeleton (underlyingColour (C := C) (fibreAt L s Y)) =
          toSkeleton (underlyingColour (C := C) (fibreAt L s' Y))).trans
        (familyClass_constantMap_abelJacobi hP hW s' Y).symm)))
  obtain ⟨g, hg, hvF⟩ := value_eq_zpow ha hm (fun G => v s G / v s' G) (fun G => Group.isUnit _)
    (fun G G' e => congrArg₂ (· / ·) (Units.ext (familyClass_constantMap_congr hW s _ _ e))
      (Units.ext (familyClass_constantMap_congr hW s' _ _ e)))
    (fun G G' => by rw [hmul, hmul, mul_div_mul_comm]) hpt F hM hFM.symm
    ((hev ⟨M, hM⟩ (ev ⟨M, hM⟩)).2 rfl)
  rw [show g = 1 from Units.ext hg, one_zpow, Units.val_one] at hvF
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨i⟩ := Quotient.exact (congrArg Units.val (div_eq_one.1 hvF))
  exact ⟨(underlyingToColours C).preimageIso i⟩

end LanglandsStatement

end
