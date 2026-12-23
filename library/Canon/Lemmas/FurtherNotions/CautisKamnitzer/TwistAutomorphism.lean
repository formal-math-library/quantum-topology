/-
The twist by a character as an automorphism of a triangulated category.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Identity
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformKernelShift
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The twist by a character is an automorphism of a triangulated category

On the derived category of modules on a diagram of graded rings the twist by `m` is an equivalence
whose inverse is the twist by `-m`.  It commutes with shifts, as do the isomorphisms that compare
its composites with the inverse and the identity, and takes distinguished triangles to
distinguished triangles.  So the derived category with these twists is a graded triangulated
category.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.twistEquivalence`, `derivedTwistEquivalence`

## Main results

* `AlgebraicGeometry.GradedRingDiagram.commShift_derivedTwistEquivalence`
* `AlgebraicGeometry.GradedRingDiagram.isTriangulated_derivedTwistEquivalence`
-/

open CategoryTheory ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The twist by `m` is an equivalence of the modules with inverse the twist by `-m`. -/
def twistEquivalence (m : ℤ) : X.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (X.twist m) (X.twist (-m))
    (twistZeroFunctorIso.symm ≪≫ (twistAddIso (add_neg_cancel m)).symm)
    (twistAddIso (neg_add_cancel m) ≪≫ twistZeroFunctorIso)

/-- **The twist by `m` on the derived category is an equivalence**, with inverse the twist by
`-m`. -/
def derivedTwistEquivalence (m : ℤ) : DerivedCategory X.Modules ≌ DerivedCategory X.Modules :=
  CategoryTheory.Equivalence.mk (X.derivedTwist m) (X.derivedTwist (-m))
    ((derivedTwistZeroIso X).symm ≪≫ (derivedTwistAddIso X (add_neg_cancel m)).symm)
    (derivedTwistAddIso X (neg_add_cancel m) ≪≫ derivedTwistZeroIso X)

instance (m : ℤ) : (X.derivedTwist m).IsEquivalence :=
  inferInstanceAs (X.derivedTwistEquivalence m).functor.IsEquivalence

/-- An isomorphism of functors applied termwise to complexes commutes with shifts. -/
instance commShift_mapHomologicalComplex {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    NatTrans.CommShift (NatIso.mapHomologicalComplex e (up ℤ)).hom ℤ where
  shift_comm x := by
    ext K n
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      HomologicalComplex.comp_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The identity functor applied termwise to complexes is the identity, compatibly with shifts. -/
instance commShift_mapHomologicalComplexIdIso {A : Type*} [Category A] [Preadditive A] :
    NatTrans.CommShift (Functor.mapHomologicalComplexIdIso A (up ℤ)).hom ℤ where
  shift_comm x := by
    ext K n
    simp [Functor.commShiftIso_id_hom_app]
    exact Category.id_comp _

/-- Twisting by zero is doing nothing, compatibly with shifts. -/
instance commShift_derivedTwistZeroIso : NatTrans.CommShift (derivedTwistZeroIso X).hom ℤ := by
  let e : (X.twist 0).mapHomologicalComplex (up ℤ) ≅ 𝟭 _ :=
    NatIso.mapHomologicalComplex twistZeroFunctorIso (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ _
  have : NatTrans.CommShift e.hom ℤ := inferInstanceAs (NatTrans.CommShift
    ((NatIso.mapHomologicalComplex twistZeroFunctorIso (up ℤ)).hom ≫
      (Functor.mapHomologicalComplexIdIso _ _).hom) ℤ)
  exact inferInstanceAs (NatTrans.CommShift ((CochainComplex.descendMapIso (X.twist 0)).inv ≫
    (CochainComplex.descendNatIso e).hom ≫ CochainComplex.descendId.hom) ℤ)

/-- Twists add compatibly with shifts. -/
instance commShift_derivedTwistAddIso {a b c : ℤ} (h : a + b = c) :
    NatTrans.CommShift (derivedTwistAddIso X h).hom ℤ := by
  let e : (X.twist a).mapHomologicalComplex (up ℤ) ⋙ (X.twist b).mapHomologicalComplex (up ℤ) ≅
      (X.twist c).mapHomologicalComplex (up ℤ) :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (X.twist a ⋙ X.twist b)) (up ℤ)).symm ≪≫
      NatIso.mapHomologicalComplex (twistAddIso h) (up ℤ)
  have he : e = Functor.mapHomologicalComplexCompIso (twistAddIso h) (up ℤ) :=
    Iso.ext (NatTrans.ext (funext fun _ => HomologicalComplex.hom_ext _ _ fun _ =>
      Category.id_comp (obj := X.Modules) _))
  have : NatTrans.CommShift e.hom ℤ := by
    rw [he]
    infer_instance
  exact inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (CochainComplex.descendMapIso (X.twist a)).inv
        (X.twist b).mapDerivedCategory ≫
      Functor.whiskerLeft _ (CochainComplex.descendMapIso (X.twist b)).inv ≫
      (CochainComplex.descendComp _ _).inv ≫ (CochainComplex.descendNatIso e).hom ≫
      (CochainComplex.descendMapIso (X.twist c)).hom) ℤ)

instance (m : ℤ) : (X.derivedTwistEquivalence m).functor.CommShift ℤ :=
  inferInstanceAs ((X.derivedTwist m).CommShift ℤ)

instance (m : ℤ) : (X.derivedTwistEquivalence m).inverse.CommShift ℤ :=
  inferInstanceAs ((X.derivedTwist (-m)).CommShift ℤ)

/-- **The twists and their inverses commute with shifts**, compatibly with each other. -/
instance commShift_derivedTwistEquivalence (m : ℤ) : (X.derivedTwistEquivalence m).CommShift ℤ :=
  Equivalence.CommShift.mk'' _ _ (inferInstanceAs (NatTrans.CommShift
    ((derivedTwistAddIso X (neg_add_cancel m)).hom ≫ (derivedTwistZeroIso X).hom) ℤ))

/-- **The twists and their inverses take distinguished triangles to distinguished triangles.** -/
instance isTriangulated_derivedTwistEquivalence (m : ℤ) :
    (X.derivedTwistEquivalence m).IsTriangulated :=
  Equivalence.IsTriangulated.mk' _ (inferInstanceAs (X.derivedTwist m).IsTriangulated)

end AlgebraicGeometry.GradedRingDiagram

end
