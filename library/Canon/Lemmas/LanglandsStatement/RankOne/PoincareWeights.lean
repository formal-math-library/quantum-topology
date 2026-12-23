import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareTensorColour

/-!
# The classes of the values of a Poincaré bundle

In the monoid of isomorphism classes of sheaves on `W` the values of a Poincaré bundle are units,
and the class at a tensor product of line bundles is the product of the classes.  So the weight
of the restriction to trivial local systems is additive in the line bundle: a value that does not
change when another is multiplied in makes that one trivial.

## Main results

* `LanglandsStatement.HasPoincareLaws.toSkeleton_familyValue_mul`: multiplicativity.
* `LanglandsStatement.HasPoincareLaws.toSkeleton_familyValue_eq_one`: trivial factors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
open InfinityCat InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Prestack k}

/-- The class of a line bundle in the monoid of isomorphism classes of sheaves is a unit. -/
theorem IsLineBundle.isUnit_toSkeleton (hW : IsSymmetricMonoidal (qcohProj W))
    {M : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle W M) :
    IsUnit (toSkeleton (underlyingColour
      (C := ⟨(QCohTensor W : SSet.{u + 1}), qcohProj W, hW⟩) M)) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor W : SSet.{u + 1}), qcohProj W, hW⟩
  obtain ⟨-, M', -, t, h, h₁⟩ := hM
  obtain ⟨w, -, e, he, hpe⟩ := id h₁
  have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
  have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
  obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := M') h ht
  obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf (C := C) h₁ ht
  exact (isUnit_toSkeleton_iff _).2 ⟨_, ⟨a.symm ≪≫ b⟩, ⟨β_ _ _ ≪≫ a.symm ≪≫ b⟩⟩

end DerivedGeometry.Prestack

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {W : Prestack k}

/-- The class of the value of a sheaf at families of local systems and of line bundles. -/
abbrev familyClass (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌)
    (p : W ⟶ (picardPrestack X).deRham) :=
  toSkeleton (underlyingColour (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}),
    Prestack.qcohProj W, hW⟩) (familyValue h P p))

/-- **The classes of a Poincaré bundle multiply.** -/
theorem HasPoincareLaws.toSkeleton_familyValue_mul (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (p : W ⟶ (picardSquare X).deRham) :
    familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap m) =
      familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X)) *
        familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X)) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact Quotient.sound (hP.nonempty_iso_underlyingColour_tensor hW h p (Iso.refl _)
    (Iso.refl _))

/-- **A factor that does not change the value is trivial**: if multiplying by the second of two
families keeps the class of a Poincaré bundle, its class at the second is `1`. -/
theorem HasPoincareLaws.toSkeleton_familyValue_eq_one (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (p : W ⟶ (picardSquare X).deRham)
    (e : familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap m) =
      familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X))) :
    familyClass hW h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X)) = 1 := by
  have hu := (hP.1.pullback (Prestack.prod.lift h
    (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X)))).isUnit_toSkeleton hW
  exact hu.mul_left_cancel (((hP.toSkeleton_familyValue_mul hW h p).symm.trans e).trans
    (mul_one _).symm)

end LanglandsStatement
