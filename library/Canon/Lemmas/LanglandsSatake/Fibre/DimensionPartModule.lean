import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenExtension

/-!
# The structure module of a part

The structure module of the part of dimension `n`, moved to `X`, is the part `O_n` of the
structure module on the components of dimension `n`. So the objects that corepresent de Rham
cohomology are the `O_n[-n]`.

## Main results

* `LanglandsSatake.nonempty_iso_structureModuleOfDim`
* `LanglandsSatake.nonempty_deRhamSummandIso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

attribute [local instance] sectionsAlgebra

/-- **The structure module of a part, moved to `X`, is the part of the structure module.** -/
theorem nonempty_iso_structureModuleOfDim (n : ℕ) :
    Nonempty ((pushforwardDModules (dimensionPartInclusion X n)).obj
      (structureModule (dimensionPartOver X n)) ≅ structureModuleOfDim X n) := by
  have hr : (dimensionPartInclusion X n).left.opensRange = dimensionLocus X n :=
    Scheme.Opens.opensRange_ι _
  have hle : ∀ W : X.left.Opens,
      dimensionLocus X n ⊓ W ≤ (dimensionPartInclusion X n).left.opensRange :=
    fun W => inf_le_left.trans hr.ge
  have hpre : ∀ W : X.left.Opens, (dimensionPartInclusion X n).left ⁻¹ᵁ W =
      (dimensionPartInclusion X n).left ⁻¹ᵁ (dimensionLocus X n ⊓ W) := fun W =>
    Opens.ext (Set.ext fun x => ⟨fun h => ⟨hr.le ⟨x, rfl⟩, h⟩, fun h => h.2⟩)
  let f : (extendFromOpen (dimensionLocus X n) (differentialOperatorSheaf X)).obj
        (structureModule X) ⟶
      (pushforwardDModules (dimensionPartInclusion X n)).obj
        (structureModule (dimensionPartOver X n)) :=
    ⟨PresheafOfModules.homMk
      { app := fun W => AddCommGrpCat.ofHom (sectionsAlgEquiv (dimensionPartInclusion X n)
          (hle W.unop) (hpre W.unop)).toAlgHom.toRingHom.toAddMonoidHom
        naturality := fun W W' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
          (restrict_sectionsAlgEquiv _ (hle W.unop) (hpre W.unop) (hle W'.unop) (hpre W'.unop)
            (inf_le_inf_left _ i.unop.le)
            ((Opens.map (dimensionPartInclusion X n).left.base).map i.unop).le s).symm) }
      fun W P s => (pullOperators_apply _
        ((dimensionPartInclusion X n).left.image_preimage_le W.unop) P inf_le_right
        (hle W.unop) ⟨_, le_rfl⟩ (hpre W.unop) s).symm⟩
  have : ∀ W, IsIso (f.val.app W) := fun W => (ConcreteCategory.isIso_iff_bijective _).2
    (sectionsAlgEquiv _ (hle W.unop) (hpre W.unop)).bijective
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  have : IsIso f := isIso_of_reflects_iso f (SheafOfModules.forget _)
  exact ⟨(asIso f).symm ≪≫
    extendFromOpenSupportedIso (isClosed_dimensionLocus' X n) (structureModule X)⟩

variable [CharZero k] [QuasiCompact X.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The objects corepresenting de Rham cohomology are the `O_n[-n]`. -/
theorem nonempty_deRhamSummandIso (i : OccurringDimension X) :
    Nonempty (deRhamSummand X i ≅
      ((singleFunctor _ 0).obj (structureModuleOfDim X i.1))⟦-(i.1 : ℤ)⟧) := by
  let S := restrictDModulesSplitFamily (fun i : OccurringDimension X => dimensionPartInclusion X i)
    (pairwise_opensRange_dimensionPartInclusion X) (iSup_opensRange_dimensionPartInclusion X)
  have : ∀ i : OccurringDimension X,
      (pushforwardDModules (dimensionPartInclusion X i)).Additive := fun _ => inferInstance
  have : ∀ i : OccurringDimension X,
      PreservesFiniteLimits (pushforwardDModules (dimensionPartInclusion X i)) :=
    S.preservesFiniteLimits
  have : ∀ i : OccurringDimension X,
      PreservesFiniteColimits (pushforwardDModules (dimensionPartInclusion X i)) :=
    S.preservesFiniteColimits
  let e : directImage (dimensionPartInclusion X i) ≅
      (pushforwardDModules (dimensionPartInclusion X i)).mapDerivedCategory :=
    Adjunction.rightAdjointUniq (shriekPullbackDirectImageAdjunction (dimensionPartInclusion X i))
      ((S.mapDerived.adj i).ofNatIsoLeft (shriekPullbackOpenIso (dimensionPartInclusion X i)).symm)
  obtain ⟨e₀⟩ := nonempty_iso_structureModuleOfDim X i.1
  exact ⟨((directImage (dimensionPartInclusion X i)).commShiftIso (-(i.1 : ℤ))).app _ ≪≫
    (shiftFunctor _ (-(i.1 : ℤ))).mapIso (e.app _ ≪≫
      (Functor.mapDerivedCategorySingleFunctor
        (pushforwardDModules (dimensionPartInclusion X i)) 0).app _ ≪≫
      (singleFunctor _ 0).mapIso e₀)⟩

end LanglandsSatake

end
