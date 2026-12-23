import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.FurtherNotions.DModuleExamples.InverseImageTensor
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.Exactness

/-!
# The derived tensor product of D-modules along the diagonal

On a smooth scheme over a field of characteristic zero the derived tensor product of two D-modules
is the derived inverse image of their external product along the diagonal: a flat resolution of the
first module computes both.

## Main results

* `ClassicalLanglands.InverseImageTensor.nonempty_derivedTensorProduct_iso_diag`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex LanglandsSatake SatakePackage.LanglandsSatake SatakePackage.ClassicalLanglands

namespace CategoryTheory.Functor

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C']

/-- A functor commuting with functors of pairs, with the second object fixed. -/
theorem nonempty_flip_exchange {T : A × B ⥤ C} {T' : A × B ⥤ C'} {F : A ⥤ A} {F' : B ⥤ B}
    {G : C ⥤ C'} {E : A ⥤ B ⥤ C} {E' : A ⥤ B ⥤ C'} (hE : E = curry.obj T) (hE' : E' = curry.obj T')
    (κ : T ⋙ G ≅ F.prod F' ⋙ T') (ε : F ≅ 𝟭 A) (ε' : F' ≅ 𝟭 B) (N : B) :
    Nonempty (E.flip.obj N ⋙ G ≅ E'.flip.obj N) := by
  subst hE hE'
  let κ' := κ ≪≫ isoWhiskerRight (NatIso.prod ε ε') T'
  exact ⟨NatIso.ofComponents (fun M => κ'.app (M, N)) fun {M M'} f =>
    κ'.hom.naturality ((f, 𝟙 N) : (M, N) ⟶ (M', N))⟩

/-- Exactness in the first argument, with functors in front of both arguments. -/
theorem exact_flip_of_prod_comp {F : A ⥤ A'} {F' : B ⥤ B'} {T : A' × B' ⥤ C} {E : A ⥤ B ⥤ C}
    {E' : A' ⥤ B' ⥤ C} (hE : E = curry.obj (F.prod F' ⋙ T)) (hE' : E' = curry.obj T) {N : B}
    (h : PreservesFiniteLimits (F ⋙ E'.flip.obj (F'.obj N)) ∧
      PreservesFiniteColimits (F ⋙ E'.flip.obj (F'.obj N))) :
    PreservesFiniteLimits (E.flip.obj N) ∧ PreservesFiniteColimits (E.flip.obj N) := by
  subst hE hE'
  obtain ⟨_, _⟩ := h
  let e : (curry.obj (F.prod F' ⋙ T)).flip.obj N ≅ F ⋙ (curry.obj T).flip.obj (F'.obj N) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp
  exact ⟨preservesFiniteLimits_of_natIso e.symm, preservesFiniteColimits_of_natIso e.symm⟩

end CategoryTheory.Functor

/-- A functor of pairs given by total complexes agrees with another functor at objects in degree
zero if it does so at a resolution of the first one. -/
theorem DerivedCategory.nonempty_iso_of_resolution {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] [Category* B] [Abelian B] [HasDerivedCategory.{w'} B]
    (P : A ⥤ A ⥤ A) [P.Additive] [∀ M, (P.obj M).Additive] [∀ M, (P.flip.obj M).Additive]
    [∀ K : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      K.HasTotal (ComplexShape.up ℤ)]
    (T : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A)
    (L : DerivedCategory B ⥤ DerivedCategory A) {E : A ⥤ B} {G : B ⥤ A} {N : A} [E.Additive]
    [G.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] (δ : E ⋙ G ≅ P.flip.obj N)
    {K : CochainComplex A ℤ} {M : A} (φ : K ⟶ (single A (ComplexShape.up ℤ) 0).obj M) [QuasiIso φ]
    (hT : ∀ J : CochainComplex A ℤ, (∀ q, 0 < q → IsZero (J.X q)) → ∃ C : CochainComplex A ℤ,
      Nonempty (CochainComplex.TotalSplitting P K J C) ∧
        Nonempty (T.obj (Q.obj K, Q.obj J) ≅ Q.obj C))
    (e : L.obj (Q.obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :
    Nonempty (T.obj ((singleFunctor A 0).obj M, (singleFunctor A 0).obj N) ≅
      L.obj ((singleFunctor B 0).obj (E.obj M))) := by
  obtain ⟨C, ⟨s⟩, ⟨e₁⟩⟩ := hT ((single A (ComplexShape.up ℤ) 0).obj N)
    fun q hq => isZero_single_obj_X _ _ _ _ hq.ne'
  let e₂ : (singleFunctor A 0).obj M ≅ Q.obj K :=
    (singleFunctorIsoCompQ A 0).app M ≪≫ (asIso (Q.map φ)).symm
  let e₃ : Q.obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (singleFunctor B 0).obj (E.obj M) :=
    asIso (Q.map ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) ≪≫
      Q.mapIso ((singleMapHomologicalComplex E (ComplexShape.up ℤ) 0).app M) ≪≫
        ((singleFunctorIsoCompQ B 0).app (E.obj M)).symm
  obtain ⟨e₄⟩ : Nonempty (C ≅
      ((P.flip.obj N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
    have h0 (n : ℤ) : n + 0 = n := add_zero n
    have hι {n p q : ℤ} (h : p + q = n) : s.ι h ≫ s.π (h0 n) ≫ s.ι (h0 n) = s.ι h := by
      obtain rfl | hq := eq_or_ne q 0
      · obtain rfl : p = n := by omega
        rw [← Category.assoc, s.ι_π, Category.id_comp]
      · exact ((P.obj (K.X p)).map_isZero (isZero_single_obj_X _ _ _ _ hq)).eq_of_src _ _
    have hπι (n : ℤ) : s.π (h0 n) ≫ s.ι (h0 n) = 𝟙 (C.X n) := by
      rw [← Category.id_comp (s.π (h0 n) ≫ s.ι (h0 n)), ← s.sum_π_ι n, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun p _ => by rw [Category.assoc, hι]
    let g (n : ℤ) : (P.obj (K.X n)).obj (((single A (ComplexShape.up ℤ) 0).obj N).X 0) ≅ C.X n :=
      ⟨s.ι (h0 n), s.π (h0 n), s.ι_π _, hπι n⟩
    let f (n : ℤ) : (P.obj (K.X n)).obj N ≅ C.X n :=
      (P.obj (K.X n)).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).symm ≪≫ g n
    have hd : ((single A (ComplexShape.up ℤ) 0).obj N).d 0 (0 + 1) = 0 :=
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 N (0 + 1) (by omega)).eq_of_tgt _ _
    refine ⟨Iso.symm (HomologicalComplex.Hom.isoOfComponents f fun i j hij => ?_)⟩
    obtain rfl : i + 1 = j := hij
    have hs : s.ι (h0 i) ≫ C.d i (i + 1) =
        (P.map (K.d i (i + 1))).app (((single A (ComplexShape.up ℤ) 0).obj N).X 0) ≫
          s.ι (h0 (i + 1)) := by
      rw [s.ι_d, hd, Functor.map_zero, zero_comp, smul_zero, add_zero]
    change ((P.obj (K.X i)).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫ s.ι (h0 i)) ≫
          C.d i (i + 1) =
      (P.map (K.d i (i + 1))).app N ≫ (P.obj (K.X (i + 1))).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫ s.ι (h0 (i + 1))
    rw [Category.assoc, hs, NatTrans.naturality_assoc]
  exact ⟨T.mapIso (Iso.prod e₂ ((singleFunctorIsoCompQ A 0).app N)) ≪≫ e₁ ≪≫
    Q.mapIso (e₄ ≪≫ ((NatIso.mapHomologicalComplex δ (ComplexShape.up ℤ)).app K).symm) ≪≫
      e.symm ≪≫ L.mapIso e₃⟩

namespace ClassicalLanglands.InverseImageTensor

open TensorAssociator

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

theorem flat_prod_snd : Flat (prod.snd : X ⨯ X ⟶ X).left :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_prod_left X X) inferInstance

theorem smooth_prod_self [Smooth X.hom] : Smooth (X ⨯ X).hom := by
  have : Smooth (prod.snd : X ⨯ X ⟶ X).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left X X) inferInstance
  rw [← Over.w (prod.snd : X ⨯ X ⟶ X)]
  infer_instance

variable [CharZero k] [Smooth X.hom]

section Modules

variable (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The inverse image of the external product along the diagonal, naturally in the first module. -/
theorem nonempty_diagonalIso :
    Nonempty ((externalProduct X X).flip.obj N ⋙ modulePullback (diag X) ≅
      (tensorFunctor X).flip.obj N) := by
  have := smooth_prod_self X
  exact CategoryTheory.Functor.nonempty_flip_exchange externalProduct_eq rfl
    (externalProductPullbackIso (diag X))
    (transferPullbackCongr (prod.lift_fst _ _) ≪≫ sheafTensorTransferIdIso X)
    (transferPullbackCongr (prod.lift_snd _ _) ≪≫ sheafTensorTransferIdIso X) N

/-- The external product with a module flat over the functions has no higher Tor with the transfer
bimodule of the diagonal. -/
theorem isTorAcyclicAt_externalProduct
    (hM : ∀ x : X.left, Module.Flat (X.left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk M.val.presheaf x)) (x : X.left) :
    (transferBimodule (diag X)).IsTorAcyclicAt x
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf (X ⨯ X)).obj ((diag X).left x)).obj
        (((externalProduct X X).obj M).obj N).val) := by
  have := smooth_prod_self X
  have := flat_prod_snd X
  have : Flat (diag X ≫ prod.snd).left := by
    rw [prod.lift_snd]
    exact inferInstanceAs (Flat (𝟙 X.left))
  rw [externalProduct_obj_obj]
  exact isTorAcyclicAt_tensor_transferPullback (diag X) prod.snd (transferPullback prod.fst M) N x
    (flat_stalk_transferPullback _ _ _ (hM _))

/-- The external product is exact in the first module. -/
theorem exact_externalProduct_flip :
    PreservesFiniteLimits ((externalProduct X X).flip.obj N) ∧
      PreservesFiniteColimits ((externalProduct X X).flip.obj N) :=
  have := smooth_prod_self X
  CategoryTheory.Functor.exact_flip_of_prod_comp
    (F := (transferBimodule (prod.fst : X ⨯ X ⟶ X)).sheafTensorOnSheaves)
    (F' := (transferBimodule (prod.snd : X ⨯ X ⟶ X)).sheafTensorOnSheaves)
    (T := tensorModules (X ⨯ X)) (E' := tensorFunctor (X ⨯ X)) externalProduct_eq rfl
    (exact_pullbackTensor_left (isPullback_prod_left X X) N)

/-- Every module has a resolution with flat terms. -/
theorem exists_flat_resolution :
    ∃ (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
      (φ : K ⟶ (single _ (ComplexShape.up ℤ) 0).obj M),
      (∀ p, 0 < p → IsZero (K.X p)) ∧ HasFlatTerms K ∧ QuasiIso φ := by
  have h (p : ℤ) (hp : 0 < p) : IsZero (((single _ (ComplexShape.up ℤ) 0).obj M).X p) :=
    isZero_single_obj_X _ _ _ _ hp.ne'
  exact ⟨_, _, isZero_sheafResolution_X (constantsHom X) _ h, hasFlatTerms_sheafResolution _,
    quasiIso_sheafResolutionAugmentation_app (constantsHom X) _ h⟩

end Modules

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ X)))]

section Functor

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ X))} [E.Additive]
  (hE : E = (externalProduct X X).flip.obj N)

include hE

/-- The derived inverse image along the diagonal of the external product of a module with a complex
with flat terms. -/
theorem nonempty_derivedInverseImage_diag_Q_iso
    {K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) (h : HasFlatTerms K) :
    Nonempty ((derivedInverseImage (diag X)).obj
        (DerivedCategory.Q.obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (((modulePullback (diag X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :=
  RelativeBimodule.nonempty_derivedTensor_Q_iso (constantsHom (X ⨯ X)) (transferBimodule (diag X))
    _ (fun p hp => E.map_isZero (hK p hp)) fun p x => by
      have h := isTorAcyclicAt_externalProduct X (K.X p) N (h p) x
      rw [← Functor.flip_obj_obj, ← hE] at h
      exact h

theorem nonempty_derivedTensorProduct_iso_of_eq [PreservesFiniteLimits E]
    [PreservesFiniteColimits E]
    (δ : E ⋙ modulePullback (diag X) ≅ (tensorFunctor X).flip.obj N) :
    Nonempty ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N) ≅
      (derivedInverseImage (diag X)).obj ((DerivedCategory.singleFunctor _ 0).obj (E.obj M))) := by
  obtain ⟨K, φ, hK, fK, _⟩ := exists_flat_resolution X M
  obtain ⟨e⟩ := nonempty_derivedInverseImage_diag_Q_iso X hE hK fK
  exact DerivedCategory.nonempty_iso_of_resolution (tensorFunctor X) (derivedTensorProduct X)
    (derivedInverseImage (diag X)) δ φ (fun J hJ => ⟨_, ⟨tensorSplitting K J hK hJ⟩,
      nonempty_derivedTensorProduct_Q_iso K J hK hJ (Or.inl fK)⟩) e

end Functor

/-- **The derived tensor product of two modules is the derived inverse image of their external
product along the diagonal.** -/
theorem nonempty_derivedTensorProduct_iso_diag
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N) ≅
      (derivedInverseImage (diag X)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (((externalProduct X X).obj M).obj N))) := by
  obtain ⟨δ⟩ := nonempty_diagonalIso X N
  obtain ⟨_, _⟩ := exact_externalProduct_flip X N
  exact nonempty_derivedTensorProduct_iso_of_eq X (E := (externalProduct X X).flip.obj N) rfl δ

end ClassicalLanglands.InverseImageTensor
