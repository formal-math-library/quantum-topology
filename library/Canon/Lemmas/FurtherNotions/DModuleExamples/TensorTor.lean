import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorAssociator
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorSwap
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PointCostalk
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# The derived tensor product of D-modules on stalks

On a smooth scheme over a field of characteristic zero the operators near a point are free over the
functions, so the stalks of the induced resolution of a D-module are a projective resolution over
the local ring. Hence the stalks of the cohomology of a derived tensor product are the Tor of the
stalks over the local ring.

## Main results

* `ClassicalLanglands.nonempty_stalk_derivedTensorProduct_iso_tor`
-/

noncomputable section

universe w u

open CategoryTheory Limits HomologicalComplex

/-- A functor that preserves homology takes the homology of a complex to that of its image. -/
def CategoryTheory.Functor.homologyObjIso {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [CategoryWithHomology A] [Preadditive B] [CategoryWithHomology B] {ι : Type*}
    {c : ComplexShape ι} (U : A ⥤ B) [U.Additive] [U.PreservesHomology]
    (K : HomologicalComplex A c) (i : ι) :
    ((U.mapHomologicalComplex c).obj K).homology i ≅ U.obj (K.homology i) :=
  (K.sc i).mapHomologyIso U

namespace DerivedCategory

variable {P A B M : Type*} [Category* P] [Category* A] [Category* B] [Category* M]
  [Preadditive P] [HasZeroObject P] [Abelian A] [Abelian B] [Abelian M]
  [HasProjectiveResolutions M] (s : P ⥤ A) [s.Additive] (U : A ⥤ B) [U.Additive]
  [U.PreservesHomology] {Λ : P ⥤ M} [Λ.Additive] {t : M ⥤ B} [t.Additive]
  {K : ChainComplex P ℕ} {N' : M} (R : ProjectiveResolution N')
  (e : (Λ.mapHomologicalComplex _).obj K ≅ R.complex) (n : ℕ)

include e in
/-- The homology of a functor at a resolution is a left derived functor. -/
theorem nonempty_homology_iso_leftDerived (T : A ⥤ A) [T.Additive] (γ : s ⋙ T ⋙ U ≅ Λ ⋙ t) :
    Nonempty (U.obj (((T.mapHomologicalComplex _).obj ((s.mapHomologicalComplex _).obj
        (K.extend ComplexShape.embeddingDownNat))).homology (-n)) ≅ (t.leftDerived n).obj N') := by
  let G := s ⋙ T ⋙ U
  have e₁ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (K.extend ComplexShape.embeddingDownNat) ≅
        ((G.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingDownNat :=
    mapExtendIso G K _
  have e₂ : (G.mapHomologicalComplex _).obj K ≅ (t.mapHomologicalComplex _).obj R.complex :=
    (NatIso.mapHomologicalComplex γ _).app K ≪≫ (t.mapHomologicalComplex _).mapIso e
  exact ⟨(U.homologyObjIso _ _).symm ≪≫
    (HomologicalComplex.homologyFunctor B _ (-n : ℤ)).mapIso e₁ ≪≫
    extendHomologyIso _ ComplexShape.embeddingDownNat (j := n) rfl ≪≫
    (HomologicalComplex.homologyFunctor B _ n).mapIso e₂ ≪≫ (R.isoLeftDerivedObj t n).symm⟩

include e in
/-- The homology of a functor of pairs given by total complexes is a left derived functor. -/
theorem nonempty_homologyFunctor_iso_leftDerived [HasDerivedCategory.{w} A] (H : A ⥤ A ⥤ A)
    [H.Additive] [∀ M, (H.obj M).Additive] [∀ M, (H.flip.obj M).Additive]
    [∀ K : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      K.HasTotal (ComplexShape.up ℤ)]
    (T : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A) {L N : A}
    (γ : s ⋙ H.flip.obj N ⋙ U ≅ Λ ⋙ t) {F : CochainComplex A ℤ}
    (φ : F ⟶ (single A (ComplexShape.up ℤ) 0).obj L) [QuasiIso φ]
    (hF : F = (s.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingDownNat))
    (hT : ∀ J : CochainComplex A ℤ, (∀ q, 0 < q → IsZero (J.X q)) → ∃ C : CochainComplex A ℤ,
      Nonempty (CochainComplex.TotalSplitting H F J C) ∧
        Nonempty (T.obj (Q.obj F, Q.obj J) ≅ Q.obj C)) :
    Nonempty (U.obj ((homologyFunctor A (-n)).obj
        (T.obj ((singleFunctor A 0).obj L, (singleFunctor A 0).obj N))) ≅
      (t.leftDerived n).obj N') := by
  obtain ⟨C, ⟨σ⟩, ⟨e₁⟩⟩ := hT ((single A (ComplexShape.up ℤ) 0).obj N)
    fun q hq => isZero_single_obj_X _ _ _ _ hq.ne'
  have j : ((H.flip.obj N).mapHomologicalComplex (ComplexShape.up ℤ)).obj F ≅ C := by
    have h0 : ∀ i : ℤ, i + 0 = i := fun i => add_zero i
    have u : ((single A (ComplexShape.up ℤ) 0).obj N).X 0 ≅ N := singleObjXSelf _ _ _
    have hd : ((single A (ComplexShape.up ℤ) 0).obj N).d 0 (0 + 1) = 0 :=
      IsZero.eq_of_tgt (isZero_single_obj_X _ _ _ _ (by norm_num)) _ _
    have key : ∀ (p q i : ℤ) (h : p + q = i),
        σ.ι h ≫ σ.π (h0 i) ≫ σ.ι (h0 i) = σ.ι h := by
      intro p q i h
      by_cases hq : q = 0
      · subst hq
        obtain rfl : p = i := by omega
        rw [← Category.assoc, σ.ι_π, Category.id_comp]
      · exact IsZero.eq_of_src
          ((H.obj (F.X p)).map_isZero (isZero_single_obj_X _ _ _ _ hq)) _ _
    have hid : ∀ i : ℤ, σ.π (h0 i) ≫ σ.ι (h0 i) = 𝟙 (C.X i) := by
      intro i
      rw [← Category.id_comp (σ.π (h0 i) ≫ σ.ι (h0 i)), ← σ.sum_π_ι i, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Category.assoc, key]
    let f (i : ℤ) : (H.obj (F.X i)).obj N ≅ C.X i :=
      (H.obj (F.X i)).mapIso u.symm ≪≫ ⟨σ.ι (h0 i), σ.π (h0 i), σ.ι_π _, hid i⟩
    refine HomologicalComplex.Hom.isoOfComponents f fun i k (hik : i + 1 = k) => ?_
    subst hik
    have h := σ.ι_d (h0 i)
    rw [hd, Functor.map_zero, Limits.zero_comp, smul_zero] at h
    replace h := h.trans (add_zero _)
    have hnat := (H.map (F.d i (i + 1))).naturality u.inv
    change ((H.obj (F.X i)).map u.inv ≫ σ.ι (h0 i)) ≫ C.d i (i + 1) =
      (H.map (F.d i (i + 1))).app N ≫ (H.obj (F.X (i + 1))).map u.inv ≫ σ.ι (h0 (i + 1))
    rw [Category.assoc, h, ← Category.assoc, hnat, Category.assoc]
  subst hF
  obtain ⟨a⟩ := nonempty_homology_iso_leftDerived s U R e n (H.flip.obj N) γ
  exact ⟨U.mapIso ((homologyFunctor A (-n)).mapIso (T.mapIso
      (Iso.prod ((singleFunctorIsoCompQ A 0).app L ≪≫ (asIso (Q.map φ)).symm)
        ((singleFunctorIsoCompQ A 0).app N)) ≪≫ e₁) ≪≫
    (homologyFunctorFactors A (-n)).app C ≪≫
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) (-n)).mapIso j.symm) ≪≫ a⟩

end DerivedCategory

namespace ClassicalLanglands

open AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry TensorProduct TensorAssociator
  SatakePackage.ClassicalLanglands SatakePackage.LanglandsSatake MonoidalCategory
open DerivedTensor (moduleStalk stalkResolution)

/-- Sheafification does not change the stalks of modules. -/
def moduleStalkUnitIso {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (y : Y) : moduleStalk R.obj y ≅
      PresheafOfModules.sheafification (𝟙 R.obj) ⋙ SheafOfModules.forget R ⋙ moduleStalk R.obj y :=
  NatIso.ofComponents (fun P => RelativeBimodule.sheafifiedModuleStalkIso P y) fun {P Q} f => by
    let η := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit
    have h (P : PresheafOfModules.{u} R.obj) :
        (RelativeBimodule.sheafifiedModuleStalkIso P y).hom = (moduleStalk R.obj y).map (η.app P) :=
      (congrArg _ ((moduleStalk R.obj y).map_id _)).trans (Category.comp_id _)
    rw [h, h]
    exact ((moduleStalk R.obj y).map_comp _ _).symm.trans
      ((congrArg (moduleStalk R.obj y).map (η.naturality f)).trans
        ((moduleStalk R.obj y).map_comp _ _))

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (x : X.left)

/-- The stalk of a presheaf of modules, over the functions. -/
abbrev stalkFunctions : PresheafOfModules.{u} (differentialOperatorSheaf X).obj ⥤
    ModuleCat.{u} (X.left.presheaf.stalk x) :=
  moduleStalk (differentialOperatorSheaf X).obj x ⋙ ModuleCat.restrictScalars (stalkCoeff X x)

/-- The resolution of a module is in degrees `≤ 0`. -/
theorem isZero_sheafResolutionColumn_X (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (p : ℤ) (hp : 0 < p) : IsZero (((sheafResolutionColumn (constantsHom X)).obj N).X p) :=
  (PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj)).map_isZero
    (isZero_extend_X _ ComplexShape.embeddingDownNat p fun n (hn : -(n : ℤ) = p) => by omega)

variable [CharZero k] [Smooth X.hom] (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The stalks of a tensor product, linearly over the functions. -/
def tensorStalkLinearEquiv : StalkProduct M N x ≃ₗ[X.left.presheaf.stalk x]
    ↑(TopCat.Presheaf.stalk (tensorOverFunctions M N).val.presheaf x) :=
  (AddEquiv.ofBijective _ (bijective_tensorStalkMap M N x)).toLinearEquiv
    (tensorStalkMap_smul M N x)

/-- The stalks of `N ⊗ M` are those of `M` tensored with those of `N`, naturally in `N`. -/
def stalkTensorFlipIso :
    stalkScalars (stalkCoeff X x) ⋙ (tensoringLeft (ModuleCat.{u} (X.left.presheaf.stalk x))).obj
        ((stalkScalars (stalkCoeff X x)).obj M) ≅
      (tensorFunctor X).flip.obj M ⋙ stalkScalars (stalkCoeff X x) :=
  NatIso.ofComponents (fun N => LinearEquiv.toModuleIso
      ((TensorProduct.comm (X.left.presheaf.stalk x) (StalkModule X M x) (StalkModule X N x)).trans
        (tensorStalkLinearEquiv x N M)))
    fun {N N'} φ => ModuleCat.hom_ext (LinearMap.ext fun t => by
      refine Eq.trans (congrArg (tensorStalkEquiv N' M x) ?_) (tensorStalkEquiv_map_left φ M x
        (TensorProduct.comm (X.left.presheaf.stalk x) (StalkModule X M x)
          (StalkModule X N x) t)).symm
      exact (LinearMap.rTensor_comm (stalkLinearMap φ x) t).symm)

/-- The same for the sheaf associated to a presheaf. -/
def stalkTensorPresheafIso :
    PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj) ⋙
        (tensorFunctor X).flip.obj M ⋙ stalkScalars (stalkCoeff X x) ≅
      stalkFunctions x ⋙ (tensoringLeft (ModuleCat.{u} (X.left.presheaf.stalk x))).obj
        ((stalkScalars (stalkCoeff X x)).obj M) :=
  Functor.isoWhiskerLeft _ (stalkTensorFlipIso x M).symm ≪≫
    Functor.isoWhiskerRight (moduleStalkUnitIso x).symm
      (ModuleCat.restrictScalars (stalkCoeff X x) ⋙
        (tensoringLeft (ModuleCat.{u} (X.left.presheaf.stalk x))).obj
          ((stalkScalars (stalkCoeff X x)).obj M))

/-- The stalks of the induced resolution are a projective resolution over the functions. -/
theorem exists_stalkFunctions_resolution :
    ∃ R : ProjectiveResolution ((stalkScalars (stalkCoeff X x)).obj N),
      Nonempty (((stalkFunctions x).mapHomologicalComplex _).obj
        ((inducedResolution (constantsHom X)).chainComplex N.val) ≅ R.complex) := by
  have : (ModuleCat.restrictScalars.{u} (stalkCoeff X x)).PreservesProjectiveObjects := by
    obtain ⟨U, hx, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
    exact ⟨fun {P} _ => projective_restrictScalars_coeff (stalkFrame X hU c hx) P⟩
  have : (ModuleCat.restrictScalars.{u} (stalkCoeff X x)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS => by
      rw [ShortComplex.exact_iff_exact_map_forget₂] at hS ⊢
      exact hS
  exact ⟨(ModuleCat.restrictScalars.{u} (stalkCoeff X x)).mapProjectiveResolution
    (stalkResolution (constantsHom X) N.val x), ⟨Iso.refl _⟩⟩

/-- The resolution of a module has flat terms. -/
theorem hasFlatTerms_sheafResolutionColumn :
    HasFlatTerms ((sheafResolutionColumn (constantsHom X)).obj N) := fun p x => by
  let S := SheafOfModules.forget (differentialOperatorSheaf X) ⋙
    moduleStalk (differentialOperatorSheaf X).obj x
  let P := S.obj (((sheafResolutionColumn (constantsHom X)).obj N).X p)
  have h : Projective P := by
    rcases lt_or_ge 0 p with hp | hp
    · exact Projective.of_iso
        ((isZero_zero _).iso (S.map_isZero (isZero_sheafResolutionColumn_X N p hp))) inferInstance
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -(n : ℤ) := ⟨(-p).toNat, by omega⟩
      refine Projective.of_iso ?_
        (DerivedTensor.projective_moduleStalk_resolution (constantsHom X) N.val (y := x) n)
      exact RelativeBimodule.sheafifiedModuleStalkIso _ x ≪≫ S.mapIso
        ((PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj)).mapIso
          (extendXIso _ ComplexShape.embeddingDownNat (i := n) rfl).symm)
  have : Module.Projective (OperatorStalk X x) P := (IsProjective.iff_projective _).2 h
  exact flat_of_projective (stalkCoeff X x) (flat_operatorStalk x) P

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **On stalks the cohomology of the derived tensor product is Tor** over the local ring. -/
theorem nonempty_stalk_derivedTensorProduct_iso_tor (n : ℕ) :
    Nonempty ((stalkScalars (stalkCoeff X x)).obj
        ((DerivedCategory.homologyFunctor _ (-n)).obj ((derivedTensorProduct X).obj
          ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N))) ≅
      ((Tor (ModuleCat.{u} (X.left.presheaf.stalk x)) n).obj
        ((stalkScalars (stalkCoeff X x)).obj M)).obj ((stalkScalars (stalkCoeff X x)).obj N)) := by
  obtain ⟨φ, _⟩ : ∃ φ : (sheafResolutionColumn (constantsHom X)).obj N ⟶
      (single _ (ComplexShape.up ℤ) 0).obj N, QuasiIso φ :=
    ⟨_, quasiIso_sheafResolutionColumnAugmentation_app (constantsHom X) N⟩
  obtain ⟨R, ⟨e⟩⟩ := exists_stalkFunctions_resolution x N
  obtain ⟨a⟩ := nonempty_derivedTensorProduct_swap X ((DerivedCategory.singleFunctor _ 0).obj M)
    ((DerivedCategory.singleFunctor _ 0).obj N)
  obtain ⟨b⟩ := DerivedCategory.nonempty_homologyFunctor_iso_leftDerived
    (PresheafOfModules.sheafification _) (stalkScalars (stalkCoeff X x)) R e n (tensorFunctor X)
    (derivedTensorProduct X) (stalkTensorPresheafIso x M) φ rfl fun J hJ =>
      ⟨_, ⟨tensorSplitting _ J (isZero_sheafResolutionColumn_X N) hJ⟩,
        nonempty_derivedTensorProduct_Q_iso _ J (isZero_sheafResolutionColumn_X N) hJ
          (Or.inl (hasFlatTerms_sheafResolutionColumn N))⟩
  exact ⟨(stalkScalars (stalkCoeff X x)).mapIso
    ((DerivedCategory.homologyFunctor _ (-n)).mapIso a) ≪≫ b⟩

end ClassicalLanglands
