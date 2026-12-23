import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorAssociator
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorStalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorFunctions

/-!
# The tensor product of two maps of D-modules

In degree zero the derived tensor product of two D-modules is, as a functor of both, their tensor
product over the functions. So on stalks two maps go to their tensor product over the local ring.
On complexes bounded above with flat terms it is, as a functor of both, the tensor product of
complexes over the functions.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

variable {P B : Type*} [Category* P] [Category* B] [HasZeroMorphisms B] [HasZeroObject B]

/-- A complex in degree zero. -/
def isoSingleOfIsZero (K : CochainComplex B ℤ) (h : ∀ i, i ≠ 0 → IsZero (K.X i)) :
    K ≅ (single B (ComplexShape.up ℤ) 0).obj (K.X 0) where
  hom := mkHomToSingle (𝟙 _) fun i hi => (h i (by simp at hi; omega)).eq_of_src _ _
  inv := mkHomFromSingle (𝟙 _) fun i hi => (h i (by simp at hi; omega)).eq_of_tgt _ _
  hom_inv_id := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
    · exact (h i hi).eq_of_src _ _
  inv_hom_id := to_single_hom_ext (by simp)

/-- A functor to complexes in degree zero, by its values. -/
def isoCompSingle (F : P ⥤ CochainComplex B ℤ) (h : ∀ M i, i ≠ 0 → IsZero ((F.obj M).X i)) :
    F ≅ (F ⋙ eval B (ComplexShape.up ℤ) 0) ⋙ single B (ComplexShape.up ℤ) 0 :=
  NatIso.ofComponents (fun M => isoSingleOfIsZero (F.obj M) (h M)) fun {M N} f =>
    to_single_hom_ext (by
      change (F.map f).f 0 ≫ (isoSingleOfIsZero _ (h N)).hom.f 0 =
        (isoSingleOfIsZero _ (h M)).hom.f 0 ≫
          ((single B (ComplexShape.up ℤ) 0).map ((F.map f).f 0)).f 0
      simp [isoSingleOfIsZero, single_map_f_self])

end CochainComplex

namespace DerivedCategory

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A] [Category* B]
  [Abelian B] [HasDerivedCategory.{w'} B]

/-- The homology in degree zero of a functor of pairs at objects in degree zero. -/
theorem nonempty_single_prod_comp_iso
    (F : CochainComplex A ℤ × CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (hF : ∀ (M : A × A) i, i ≠ 0 → IsZero ((F.obj
      (((single A (ComplexShape.up ℤ) 0).prod (single A (ComplexShape.up ℤ) 0)).obj M)).X i))
    (T : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A)
    (D : DerivedCategory B ⥤ DerivedCategory A) (τ : Q.prod Q ⋙ T ≅ (F ⋙ Q) ⋙ D)
    (V : B ⥤ A) (η : singleFunctor B 0 ⋙ D ⋙ homologyFunctor A 0 ≅ V) :
    Nonempty ((singleFunctor A 0).prod (singleFunctor A 0) ⋙ T ⋙ homologyFunctor A 0 ≅
      (single A (ComplexShape.up ℤ) 0).prod (single A (ComplexShape.up ℤ) 0) ⋙ F ⋙
        eval _ _ 0 ⋙ V) := by
  let S := (single A (ComplexShape.up ℤ) 0).prod (single A (ComplexShape.up ℤ) 0)
  let e₁ : (singleFunctor A 0).prod (singleFunctor A 0) ≅ S ⋙ Q.prod Q :=
    NatIso.prod (singleFunctorIsoCompQ A 0) (singleFunctorIsoCompQ A 0)
  let e₂ := CochainComplex.isoCompSingle (S ⋙ F) hF
  exact ⟨Functor.isoWhiskerRight e₁ (T ⋙ homologyFunctor A 0) ≪≫
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight τ (homologyFunctor A 0)) ≪≫
    Functor.isoWhiskerRight e₂ (Q ⋙ D ⋙ homologyFunctor A 0) ≪≫
    Functor.isoWhiskerLeft ((S ⋙ F) ⋙ eval B (ComplexShape.up ℤ) 0)
      (Functor.isoWhiskerRight (singleFunctorIsoCompQ B 0).symm (D ⋙ homologyFunctor A 0) ≪≫ η)⟩

/-- A functor of pairs on the derived category is compared with a functor on complexes. -/
theorem exists_natTrans_prod {T : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A}
    {E : CochainComplex A ℤ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {D : DerivedCategory B ⥤ DerivedCategory A} (τ : Q.prod Q ⋙ T ≅ (E ⋙ Q) ⋙ D)
    {C G : CochainComplex B ℤ ⥤ CochainComplex A ℤ} (f : Q ⋙ D ≅ C ⋙ Q) (a : C ⟶ G) :
    ∃ η : Q.prod Q ⋙ T ⟶ (E ⋙ G) ⋙ Q, ∀ K L : CochainComplex A ℤ,
      QuasiIso (a.app (E.obj (K, L))) → IsIso (η.app (K, L)) := by
  refine ⟨τ.hom ≫ Functor.whiskerLeft E (f.hom ≫ Functor.whiskerRight a Q), fun K L _ => ?_⟩
  have : IsIso (Q.map (a.app (E.obj (K, L)))) := inferInstance
  exact inferInstanceAs (IsIso (τ.hom.app (K, L) ≫ f.hom.app (E.obj (K, L)) ≫
    Q.map (a.app (E.obj (K, L)))))

end DerivedCategory

/-- A natural isomorphism on the values of a functor to abelian groups. -/
theorem CategoryTheory.NatIso.map_map_inv_app_apply {P C : Type*} [Category* P] [Category* C]
    {H T : P ⥤ C} (I : H ≅ T) (G : C ⥤ AddCommGrpCat.{u}) {p q : P} (f : p ⟶ q)
    (t : G.obj (T.obj p)) :
    G.map (H.map f) (G.map (I.inv.app p) t) = G.map (I.inv.app q) (G.map (T.map f) t) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp, ← G.map_comp,
    I.inv.naturality]

namespace ClassicalLanglands

open AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry TensorProduct
  SatakePackage.LanglandsSatake LanglandsSatake
open DerivedTensor (stalkObj moduleStalk)
open TensorAssociator

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **In degree zero the derived tensor product of two modules is their tensor product over the
functions**, as a functor of both. -/
theorem nonempty_homology_derivedTensorProduct_iso_tensorModules
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    Nonempty ((DerivedCategory.singleFunctor _ 0).prod (DerivedCategory.singleFunctor _ 0) ⋙
      derivedTensorProduct X ⋙ DerivedCategory.homologyFunctor _ 0 ≅ tensorModules X) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  exact DerivedCategory.nonempty_single_prod_comp_iso (externalTensor X)
    (fun M i hi => isZero_externalTensor_single_X M.1 M.2 hi) (derivedTensorProduct X)
    (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X))
    derivedTensorProductFactors _
    (RelativeBimodule.derivedTensorSingleHomologyIso (biConstantsHom X) (bidifferentialBimodule X))

variable {X} [CharZero k] [Smooth X.hom]

/-- The stalks of a functor of pairs isomorphic to the tensor product over the functions. -/
theorem exists_stalk_equiv_of_natIso
    {H : SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf X)}
    (I : H ≅ tensorModules X) (x : X.left) :
    ∃ e : ∀ M N, StalkProduct M N x ≃+ stalkObj (H.obj (M, N)).val x,
      (∀ M N (r : X.left.presheaf.stalk x) t, e M N (r • t) = stalkCoeff X x r • e M N t) ∧
      (∀ M N (U : X.left.Opens) (hx : x ∈ U) (v : differentialOperatorsOn X U), IsVectorField v →
        ∀ (a : stalkObj M.val x) (b : stalkObj N.val x),
          operatorGerm X x hx v • e M N (a ⊗ₜ b) =
            e M N ((operatorGerm X x hx v • a) ⊗ₜ b) + e M N (a ⊗ₜ (operatorGerm X x hx v • b))) ∧
      ∀ {M M' N N'} (φ : M ⟶ M') (ψ : N ⟶ N') t,
        stalkLinearMap (H.map ((φ, ψ) : (M, N) ⟶ (M', N'))) x (e M N t) =
          e M' N' (TensorProduct.map (stalkLinearMap φ x) (stalkLinearMap ψ x) t) := by
  let j : ∀ M N, stalkObj (tensorOverFunctions M N).val x ≃ₗ[OperatorStalk X x]
      stalkObj (H.obj (M, N)).val x := fun M N =>
    ((moduleStalk (differentialOperatorSheaf X).obj x).mapIso
      ((SheafOfModules.forget _).mapIso (I.app (M, N)).symm)).toLinearEquiv
  refine ⟨fun M N => (tensorStalkEquiv M N x).trans (j M N).toAddEquiv, fun M N r t => ?_,
    fun M N U hx v hv a b => ?_, fun {M M' N N'} φ ψ t => ?_⟩
  · exact (congrArg (j M N) (tensorStalkMap_smul M N x r t)).trans ((j M N).map_smul _ _)
  · refine ((j M N).map_smul _ _).symm.trans ((congrArg (j M N)
      (operatorGerm_smul_tensorStalkMap M N hv hx a b)).trans ?_)
    exact (congrArg (j M N) (map_add (tensorStalkMap M N x) _ _)).trans ((j M N).map_add _ _)
  · have h := tensorStalkEquiv_map φ ψ x t
    rw [curry_map_app_comp_obj_map] at h
    exact (NatIso.map_map_inv_app_apply I
      (SheafOfModules.stalkAb (differentialOperatorSheaf X) x) ((φ, ψ) : (M, N) ⟶ (M', N'))
      (tensorStalkEquiv M N x t)).trans (congrArg (j M' N') h)

variable (X) in
/-- **On complexes bounded above with flat terms the derived tensor product is the tensor product of
complexes**, as a functor of both. -/
theorem exists_natTrans_tensorComplex
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ∃ η : DerivedCategory.Q.prod DerivedCategory.Q ⋙ derivedTensorProduct X ⟶
        (externalTensor X ⋙ (bidifferentialBimodule X).sheafTensorOnSheaves.mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q,
      ∀ (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (a b : ℤ),
        (∀ p, a < p → IsZero (K.X p)) → (∀ q, b < q → IsZero (L.X q)) →
          HasFlatTerms K ∨ HasFlatTerms L → IsIso (η.app (K, L)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨η, h⟩ := DerivedCategory.exists_natTrans_prod (derivedTensorProductFactors (X := X))
    (RelativeBimodule.derivedTensorFactors (biConstantsHom X) (bidifferentialBimodule X))
    (RelativeBimodule.tensorComplexAugmentation (biConstantsHom X) (bidifferentialBimodule X))
  exact ⟨η, fun K L a b hK hL hf => h K L
    (RelativeBimodule.quasiIso_tensorComplexAugmentation_app _ _ _
      (isZero_externalTensor_X K L hK hL) fun p =>
        (RelativeBimodule.quasiIso_tensorResolutionAugmentation_iff _ _ _).2 fun x =>
          isTorAcyclicAt_externalTensor K L hK hL hf p x)⟩

end ClassicalLanglands

end
