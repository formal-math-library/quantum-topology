import Canon.Lemmas.GeometricCanonicalBasis.CommutativeClasses
import Canon.Lemmas.GeometricCanonicalBasis.TensorFunctor

/-!
# Derived tensor products with the unit and its shifts

The derived tensor product with the unit is the identity, and the one with a shift of the unit is
the shift. A quasi-isomorphism of K-flat complexes induces an isomorphism of their derived tensor
products with every complex that has a K-flat resolution.

## Main definitions and results

* `derivedTensorUnitIso`: the tensor product of the unit with a K-flat complex is that complex.
* `derivedTensorIsoShift`: the derived tensor product with a shift of the unit.
* `isIso_derivedTensorMap_app`: quasi-isomorphisms of K-flat complexes.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {P Q : CochainComplex C ℤ}

variable [HasCountableCoproducts C]

/-- The tensor product with a shifted complex is the shifted tensor product. -/
def tensorComplexShiftIso (Q : CochainComplex C ℤ) (n : ℤ) :
    tensorComplex (Q⟦n⟧) ≅ tensorComplex Q ⋙ shiftFunctor (CochainComplex C ℤ) n :=
  NatIso.ofComponents (fun K ↦ CochainComplex.mapBifunctorShift₂Iso K Q (curriedTensor C) n)
    fun φ ↦ (NatTrans.shift_app_comm ((curriedTensor C).map₂CochainComplex.map φ) n Q).symm

variable [BraidedCategory C] [HasDerivedCategory.{w} C] {hP : P.IsKFlat} (hQ : Q.IsKFlat)

/-- The derived tensor product of the unit with a K-flat complex is that complex. -/
def derivedTensorUnitIso :
    (derivedTensor hQ).obj (DerivedCategory.Q.obj (tensorUnit C (up ℤ))) ≅
      DerivedCategory.Q.obj Q :=
  (derivedTensorFactors hQ).app _ ≪≫ DerivedCategory.Q.mapIso (HomologicalComplex.leftUnitor Q)

variable {hQ} in
/-- The derived tensor product of the unit with a K-flat complex is natural in this complex. -/
theorem derivedTensorUnitIso_naturality (φ : P ⟶ Q) :
    (derivedTensorMap φ).app _ ≫ (derivedTensorUnitIso hQ).hom =
      (derivedTensorUnitIso hP).hom ≫ DerivedCategory.Q.map φ := by
  have h : (tensorComplexMap φ).app (tensorUnit C (up ℤ)) ≫
      (HomologicalComplex.leftUnitor Q).hom = (HomologicalComplex.leftUnitor P).hom ≫ φ :=
    (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).1 ((complexLeftUnitor C).hom.naturality φ)).symm)
  have h' := ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map h)).trans
    (DerivedCategory.Q.map_comp _ _)
  rw [derivedTensorMap_app]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_ h'))
  exact congrArg (_ ≫ ·) (Iso.inv_hom_id_app_assoc _ _ _)

/-- The derived tensor product with the unit is the identity. -/
def derivedTensorTensorUnitIso : derivedTensor (isKFlat_tensorUnit C) ≅ 𝟭 (DerivedCategory C) :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
    (DerivedCategory.Q ⋙ derivedTensor (isKFlat_tensorUnit C)) (DerivedCategory.Q ⋙ 𝟭 _) _ _
    (derivedTensorFactors (isKFlat_tensorUnit C) ≪≫
      Functor.isoWhiskerRight (complexRightUnitor C).symm DerivedCategory.Q)

/-- The derived tensor product with a shifted complex is the shifted derived tensor product. -/
def derivedTensorShiftIso (n : ℤ) :
    derivedTensor (isKFlat_shift hQ n) ≅ derivedTensor hQ ⋙ shiftFunctor (DerivedCategory C) n :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
    (DerivedCategory.Q ⋙ derivedTensor (isKFlat_shift hQ n))
    (DerivedCategory.Q ⋙ derivedTensor hQ ⋙ shiftFunctor (DerivedCategory C) n) _ _
    (derivedTensorFactors (isKFlat_shift hQ n) ≪≫
      Functor.isoWhiskerRight (tensorComplexShiftIso Q n) DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft (tensorComplex Q) (DerivedCategory.Q.commShiftIso n) ≪≫
      Functor.isoWhiskerRight (derivedTensorFactors hQ).symm (shiftFunctor (DerivedCategory C) n))

/-- The derived tensor products with isomorphic complexes are isomorphic. -/
def derivedTensorMapIso (e : P ≅ Q) : derivedTensor hP ≅ derivedTensor hQ where
  hom := derivedTensorMap e.hom
  inv := derivedTensorMap e.inv
  hom_inv_id := by rw [← derivedTensorMap_comp, e.hom_inv_id, derivedTensorMap_id]
  inv_hom_id := by rw [← derivedTensorMap_comp, e.inv_hom_id, derivedTensorMap_id]

/-- The derived tensor product with a shift of the unit is the shift. -/
def derivedTensorIsoShift (n : ℤ) (e : Q ≅ (tensorUnit C (up ℤ))⟦n⟧) :
    derivedTensor hQ ≅ shiftFunctor (DerivedCategory C) n :=
  derivedTensorMapIso (isKFlat_shift (isKFlat_tensorUnit C) n) e ≪≫
    derivedTensorShiftIso (isKFlat_tensorUnit C) n ≪≫
    Functor.isoWhiskerRight derivedTensorTensorUnitIso (shiftFunctor (DerivedCategory C) n) ≪≫
    Functor.leftUnitor _

omit [HasDerivedCategory.{w} C] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The symmetry of tensor products of complexes is natural in the second complex. -/
theorem tensorComplexBraiding_hom_naturality (K : CochainComplex C ℤ) (φ : P ⟶ Q) :
    tensorHom (𝟙 K) φ ≫ (tensorComplexBraiding K Q).hom =
      (tensorComplexBraiding K P).hom ≫ tensorHom φ (𝟙 K) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ ?_
  simp only [tensorComplexBraiding, Iso.trans_hom, HomologicalComplex.comp_f,
    ι_mapBifunctorMap_assoc, HomologicalComplex₂.total.mapIso_hom,
    HomologicalComplex₂.ιTotal_map_assoc, Category.assoc]
  simp

variable {hQ} in
/-- A quasi-isomorphism of K-flat complexes induces an isomorphism of the derived tensor products
with a complex that has a K-flat resolution. -/
theorem isIso_derivedTensorMap_app (φ : P ⟶ Q) [QuasiIso φ] {A : DerivedCategory C}
    {K : CochainComplex C ℤ} (hK : K.IsKFlat) (e : DerivedCategory.Q.obj K ≅ A) :
    IsIso ((derivedTensorMap φ : derivedTensor hP ⟶ derivedTensor hQ).app A) := by
  refine (NatTrans.isIso_app_iff_of_iso _ e).1 ?_
  have h₁ := quasiIso_tensorHom_id hK φ
  have h₂ : QuasiIso ((tensorComplexMap φ).app K) := (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (tensorComplexBraiding K P) (tensorComplexBraiding K Q)
      (tensorComplexBraiding_hom_naturality K φ).symm)).2 h₁
  rw [derivedTensorMap_app]
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
