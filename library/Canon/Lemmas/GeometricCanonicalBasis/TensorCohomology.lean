import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Canon.Lemmas.GeometricCanonicalBasis.KFlatResolution
import Canon.Lemmas.GeometricCanonicalBasis.RightExact
import Canon.Lemmas.GeometricCanonicalBasis.TensorProduct

/-!
# The highest cohomology of a derived tensor product

The tensor product of sheaves of modules is right exact. So the cohomology in degree `0` of the
derived tensor product of two sheaves `F` and `G` is the sheaf associated with the presheaf
`U ↦ F(U) ⊗ G(U)`.

## Main results

* `preservesFiniteColimits_tensorLeft`: the tensor product of sheaves of modules is right exact.
* `AdicComplex.IsTensorProduct.nonempty_homology_iso`: the cohomology in degree `0`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Sheaf

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}} (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify J AddCommGrpCat.{u + 1}]

attribute [local instance] sheafOfModulesMonoidalCategory moduleSheafificationMonoidal
  isMonoidal_inverseImage_W_toPresheaf

/-- The tensor product of sheaves of modules is right exact. -/
theorem preservesFiniteColimits_tensorLeft
    (Z : SheafOfModules.{u + 1} (⟨_, hR⟩ : Sheaf J RingCat.{u + 1})) :
    PreservesFiniteColimits (tensorLeft Z) := by
  let L := moduleSheafification hR
  let adj := PresheafOfModules.sheafificationAdjunction.{u + 1}
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}).obj)
  have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits L := PreservesColimitsOfSize.preservesFiniteColimits L
  have (P : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) :
      PreservesFiniteColimits (tensorLeft P) := PreservesColimitsOfSize.preservesFiniteColimits _
  have : PreservesFiniteColimits (L ⋙ tensorLeft Z) := preservesFiniteColimits_of_natIso
    ((Functor.Monoidal.commTensorLeft L _).symm ≪≫
      Functor.isoWhiskerLeft L ((curriedTensor _).mapIso ((asIso adj.counit).app Z)))
  exact preservesFiniteColimits_of_comp adj _

/-- The sheaf associated with the tensor product of the presheaves that underlie two sheaves of
modules is the tensor product of the sheaves. -/
theorem nonempty_sheafification_tensor_iso
    (F G : SheafOfModules.{u + 1} (⟨_, hR⟩ : Sheaf J RingCat.{u + 1})) :
    Nonempty ((moduleSheafification hR).obj (MonoidalCategory.tensorObj
      (C := PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) F.val G.val) ≅ F ⊗ G) := by
  let e (F : SheafOfModules.{u + 1} (⟨_, hR⟩ : Sheaf J RingCat.{u + 1})) :
      (moduleSheafification hR).obj F.val ≅ F :=
    (asIso (PresheafOfModules.sheafificationAdjunction.{u + 1}
      (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}).obj)).counit).app F
  exact ⟨(Functor.Monoidal.μIso (moduleSheafification hR) _ _).symm ≪≫ (e F ⊗ᵢ e G)⟩

end Sheaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

attribute [local instance] AdicSheaf.monoidalCategory AdicSheaf.symmetricCategory
  AdicSheaf.monoidalPreadditive

/-- The cohomology in degree `0` of the derived tensor product of two sheaves is the sheaf
associated with the tensor product of the underlying presheaves. -/
theorem AdicComplex.IsTensorProduct.nonempty_homology_iso {F G : AdicSheaf ℓ X}
    {M : AdicComplex ℓ X}
    (h : IsTensorProduct ((Plus.singleFunctor _ 0).obj F) ((Plus.singleFunctor _ 0).obj G) M) :
    Nonempty ((Plus.homologyFunctor _ 0).obj M ≅
      (PresheafOfModules.sheafification (𝟙 (coefficientSheaf ℓ X).obj)).obj
        (MonoidalCategory.tensorObj (C := PresheafOfModules.{u + 1}
          (coefficientPresheaf ℓ X ⋙ forget₂ CommRingCat RingCat)) F.val G.val)) := by
  obtain ⟨P, P', hP, -, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  let S := HomologicalComplex.single (AdicSheaf ℓ X) (.up ℤ) 0
  have : CochainComplex.IsStrictlyLE (S.obj G) 0 := inferInstance
  obtain ⟨R, π, hπ, hn, hR, -⟩ := AdicSheaf.exists_isKFlat (S.obj G) 0
  have := hπ.quasiIsoAt 0
  have : PreservesFiniteColimits (tensorLeft F) :=
    preservesFiniteColimits_tensorLeft (coefficientSheaf ℓ X).property F
  obtain ⟨d⟩ := nonempty_homology_map_iso (tensorLeft F) R 0
  obtain ⟨e⟩ := nonempty_tensorObj_iso₂ (K := S.obj F) hR hP
    (((singleFunctorIsoCompQ _ 0).app F).symm ≪≫ a.symm)
    (asIso (Q.map π) ≪≫ ((singleFunctorIsoCompQ _ 0).app G).symm ≪≫ b.symm)
  obtain ⟨f⟩ := nonempty_sheafification_tensor_iso (coefficientSheaf ℓ X).property F G
  exact ⟨(homologyFunctor _ 0).mapIso (c.symm ≪≫ e.symm ≪≫
      Q.mapIso (FoamCat.mapBifunctorSingleIso (curriedTensor _) F R).symm) ≪≫
    (homologyFunctorFactors _ 0).app _ ≪≫ d ≪≫ (tensorLeft F).mapIso (isoOfQuasiIsoAt π 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 G) ≪≫ f.symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
