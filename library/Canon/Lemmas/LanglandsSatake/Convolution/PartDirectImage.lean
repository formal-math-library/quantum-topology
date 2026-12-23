import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitOpen
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage
import Canon.Lemmas.LanglandsSatake.DerivedCategory.SingleIsoOfMinus
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Derived homomorphisms out of the transfer bimodule on an open and closed part

Let `f : X ⟶ Y` be a smooth morphism and `j : V ⟶ X` the inclusion of an open and closed
subscheme on which `f` has relative dimension `d`. On the modules coming from `V` the right adjoint
`RHom(D_{X→Y}, -)` of the inverse image is the de Rham direct image shifted by `-d`.

## Main results

* `LanglandsSatake.nonempty_kInjectiveDerived_clopen_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.SixOperations

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {V X Y : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth X.hom] [Smooth Y.hom]

section Exact

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable (j : V ⟶ X) [IsOpenImmersion j.left]

omit [CharZero k] [IsAlgClosed k] [Smooth V.hom] [Smooth X.hom] in
/-- The direct image of modules from an open and closed subscheme is right exact. -/
theorem preservesFiniteColimits_pushforwardDModules
    (hj : IsClosed (j.left.opensRange : Set X.left)) :
    PreservesFiniteColimits (pushforwardDModules j) := by
  let U : X.left.Opens := ⟨(j.left.opensRange : Set X.left)ᶜ, hj.isOpen_compl⟩
  let W : Bool → Over (Spec (CommRingCat.of k)) := fun b =>
    bif b then V else Over.mk (U.ι ≫ X.hom)
  let i : ∀ b, W b ⟶ X := fun b => match b with
    | true => j
    | false => Over.homMk U.ι rfl
  have : ∀ b, IsOpenImmersion (i b).left := fun b => match b with
    | true => ‹_›
    | false => inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion (Over.homMk U.ι rfl : Over.mk (U.ι ≫ X.hom) ⟶ X).left :=
    inferInstanceAs (IsOpenImmersion U.ι)
  have hU : (Over.homMk U.ι rfl : Over.mk (U.ι ≫ X.hom) ⟶ X).left.opensRange = U :=
    U.opensRange_ι
  have hdisj : Pairwise fun a b => (i a).left.opensRange ⊓ (i b).left.opensRange = ⊥ := by
    intro a b hab
    refine eq_bot_iff.2 fun x ⟨ha, hb⟩ => ?_
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact (hU.le ha hb).elim
    · exact (hU.le hb ha).elim
    · exact (hab rfl).elim
  have hcov : ⨆ b, (i b).left.opensRange = ⊤ := by
    refine eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ?_
    by_cases hx : x ∈ j.left.opensRange
    · exact ⟨true, hx⟩
    · exact ⟨false, hU.ge hx⟩
  exact (restrictDModulesSplitFamily i hdisj hcov).preservesFiniteColimits true

end Exact

variable (f : X ⟶ Y) [Smooth f.left] (j : V ⟶ X) [IsOpenImmersion j.left]
  [IsClosedImmersion j.left] (d : ℕ) [SmoothOfRelativeDimension d (j ≫ f).left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- **`RHom(D_{X→Y}, j_* M) ≅ f_* (j_* M)[-d]`**, naturally in the module `M` on an open and closed
subscheme on which `f` has relative dimension `d`. -/
theorem nonempty_kInjectiveDerived_clopen_iso :
    Nonempty (pushforwardDModules j ⋙ singleFunctor _ 0 ⋙
        kInjectiveDerived (transferBimodule f).sheafHom ≅
      pushforwardDModules j ⋙ singleFunctor _ 0 ⋙ directImage f ⋙
        shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))
          (-(d : ℤ))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf V))
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf V)
  have : Smooth (j ≫ f).left := SmoothOfRelativeDimension.smooth d _
  have := (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule (j ≫ f)).preservesFiniteLimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule (j ≫ f)).preservesFiniteColimits_sheafTensorOnSheaves
  have := comp_preservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves (restrictDModules j)
  have := comp_preservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves
    (restrictDModules j)
  -- The left adjoints compose, so the right adjoints do.
  let e : (transferBimodule f).sheafTensorOnSheaves ⋙ restrictDModules j ≅
      (transferBimodule (j ≫ f)).sheafTensorOnSheaves :=
    Functor.isoWhiskerLeft _ (sheafTensorTransferIso j).symm ≪≫ transferPullbackCompIso j f
  let adj₁ : (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory ⊣
      kInjectiveDerived (transferBimodule f).sheafHom :=
    RelativeBimodule.derivedSheafTensorAdjunction
  let adj₂ : (transferBimodule (j ≫ f)).sheafTensorOnSheaves.mapDerivedCategory ⊣
      kInjectiveDerived (transferBimodule (j ≫ f)).sheafHom :=
    RelativeBimodule.derivedSheafTensorAdjunction
  let eR : directImage j ⋙ kInjectiveDerived (transferBimodule f).sheafHom ≅
      kInjectiveDerived (transferBimodule (j ≫ f)).sheafHom :=
    ((adj₁.comp (restrictDModulesDirectImageAdjunction j)).ofNatIsoLeft
      ((Functor.mapDerivedComp _ _).symm ≪≫ NatIso.mapDerived e)).rightAdjointUniq adj₂
  -- The direct image of `M` from `V` is `j_* M` in degree zero.
  have : PreservesFiniteLimits (pushforwardDModules j) :=
    have : PreservesLimitsOfSize.{0, 0} (pushforwardDModules j) :=
      (restrictDModulesAdjunction j).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have := preservesFiniteColimits_pushforwardDModules j j.left.isClosedEmbedding.isClosed_range
  let C := SheafOfModules.{u} (differentialOperatorSheaf V)
  let eP : singleFunctor C 0 ⋙ directImage j ≅ pushforwardDModules j ⋙ singleFunctor _ 0 :=
    Functor.isoWhiskerLeft _ (directImageOpenIso j) ≪≫
      Functor.isoWhiskerLeft _ (kInjectiveDerivedIsoOfExact (pushforwardDModules j) fun K => by
        have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
        obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} C
        exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩).symm ≪≫
      (pushforwardDModules j).mapDerivedCategorySingleFunctor 0
  obtain ⟨eD⟩ := nonempty_minus_derivedSheafHom_iso_directImage (j ≫ f) d
  obtain ⟨eC⟩ := nonempty_directImage_comp_iso j f
  let R := kInjectiveDerived (transferBimodule f).sheafHom
  let R' := kInjectiveDerived (transferBimodule (j ≫ f)).sheafHom
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eP.symm R ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eR ≪≫
    (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (singleFunctor C 0 ⋙ R') ((shiftEquiv _ (d : ℤ)).unitIso) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ singleIsoOfMinus 0 eD ≪≫
      (singleIsoOfMinus 0 eC).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eP (directImage f) ≪≫ Functor.associator _ _ _)
      (shiftFunctor _ (-(d : ℤ))) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)⟩

end LanglandsSatake

end
