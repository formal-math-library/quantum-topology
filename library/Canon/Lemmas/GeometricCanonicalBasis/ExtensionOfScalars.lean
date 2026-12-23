import Canon.Lemmas.GeometricCanonicalBasis.PullbackTensor

/-!
# Inverse images along fully faithful functors

Let `F` be a fully faithful functor and let `φ : R ⟶ F^* S` be a morphism of presheaves of
commutative rings. The inverse image of a presheaf of `R`-modules `M` has the sections
`S(F U) ⊗ M(U)` over `F U`. For the identity functor this says that the inverse image is the
extension of scalars.

## Main definitions and results

* `pullbackSection`: the section of the inverse image given by a section.
* `isIso_tensorToPushforward`: the sections of the inverse image over the objects `F U`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory PresheafOfModules TensorProduct Functor

namespace ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {F : C ⥤ D}

section

variable {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {S : Dᵒᵖ ⥤ RingCat.{u + 1}} (φ : R ⟶ F.op ⋙ S)

/-- The direct image of presheaves of modules preserves colimits. -/
theorem preservesColimits_pushforward :
    PreservesColimitsOfSize.{u + 1, u + 1} (pushforward.{u + 1} φ) where
  preservesColimitsOfShape := ⟨⟨fun hc ↦ ⟨evaluationJointlyReflectsColimits _ _ fun U ↦
    isColimitOfPreserves (ModuleCat.restrictScalars (φ.app U).hom)
      (isColimitOfPreserves (evaluation S (F.op.obj U)) hc)⟩⟩⟩

end

variable {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}} {S : Dᵒᵖ ⥤ CommRingCat.{u + 1}}
  (φ : R ⋙ forget₂ CommRingCat RingCat ⟶ F.op ⋙ S ⋙ forget₂ CommRingCat RingCat)

attribute [local instance] isRightAdjoint_pushforward isLeftAdjoint_pullback pushforwardLaxMonoidal
  preservesColimits_pushforward

/-- The map `φ_* S ⊗ M ⟶ φ_* φ^* M`. -/
def tensorToPushforward : tensorLeft ((pushforward φ).obj
    (𝟙_ (PresheafOfModules.{u + 1} (S ⋙ forget₂ CommRingCat RingCat)))) ⟶
      PresheafOfModules.pullback.{u + 1} φ ⋙ pushforward φ where
  app M := _ ◁ (pullbackPushforwardAdjunction φ).unit.app M ≫ LaxMonoidal.μ (pushforward φ) _ _ ≫
    (pushforward φ).map (λ_ _).hom
  naturality M N f := by
    have h := (pullbackPushforwardAdjunction φ).unit.naturality f
    change _ ◁ f ≫ _ = _
    dsimp only [Functor.id_map, Functor.comp_map] at h ⊢
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
      LaxMonoidal.μ_natural_right_assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, MonoidalCategory.leftUnitor_naturality]

/-- The section of an inverse image given by a section. -/
def pullbackSection {M : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)} {U : C}
    (m : M.obj (op U)) : ((PresheafOfModules.pullback φ).obj M).obj (op (F.obj U)) :=
  ((pullbackPushforwardAdjunction φ).unit.app M).app (op U) m

variable [F.Full] [F.Faithful]

/-- For a free presheaf of modules the map `φ_* S ⊗ M ⟶ φ_* φ^* M` is bijective. -/
theorem bijective_tensorToPushforward_of_isFreeOn
    {M : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)} {V : C} {m : M.obj (op V)}
    (hm : IsFreeOn M m) (U : C) :
    Function.Bijective (((tensorToPushforward φ).app M).app (op U)) := by
  classical
  obtain ⟨b, hb⟩ := hm.exists_basis U
  obtain ⟨b', hb'⟩ := (hm.pullback φ).exists_basis (F.obj U)
  let c := b'.reindex (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm
  let N := (pushforward φ).obj (𝟙_ (PresheafOfModules.{u + 1} (S ⋙ forget₂ CommRingCat RingCat)))
  let e := TensorProduct.equivFinsuppOfBasisRight (R := R.obj (op U)) (M := N.obj (op U))
    (N := M.obj (op U)) b
  let T := (((tensorToPushforward φ).app M).app (op U)).hom
  have h (x : (U ⟶ V) →₀ S.obj (op (F.obj U))) : T (e.symm x) = c.repr.symm x := by
    induction x using Finsupp.induction_linear with
    | zero =>
      exact ((congrArg T (map_zero e.symm)).trans (map_zero T)).trans (map_zero c.repr.symm).symm
    | add x y hx hy =>
      exact ((congrArg T (map_add e.symm x y)).trans (map_add T _ _)).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add c.repr.symm x y).symm)
    | single a r =>
      have h₁ : e.symm (Finsupp.single a r) = tmulSection (M := N) (show N.obj (op U) from r)
          (b a) :=
        (TensorProduct.equivFinsuppOfBasisRight_symm_apply b _).trans
          (Finsupp.sum_single_index (TensorProduct.zero_tmul _ _))
      have h₂ : pullbackSection φ (b a) = c a := by
        rw [Module.Basis.reindex_apply, hb, hb']
        exact PresheafOfModules.naturality_apply
          ((pullbackPushforwardAdjunction φ).unit.app M) a.op m
      refine (congrArg T h₁).trans ?_
      refine Eq.trans ?_ (c.repr_symm_single a r).symm
      rw [← h₂]
      rfl
  exact (Function.Bijective.of_comp_iff T e.symm.bijective).1
    (Eq.mpr (congrArg Function.Bijective (funext h)) c.repr.symm.bijective)

/-- The direct image of the inverse image of `M` along a fully faithful functor is the tensor
product of `M` with the direct image of the presheaf of rings. -/
theorem isIso_tensorToPushforward
    (M : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)) :
    IsIso ((tensorToPushforward φ).app M) :=
  isIso_app_of_free (tensorToPushforward φ) (fun V ↦ by
    have h := bijective_tensorToPushforward_of_isFreeOn φ (isFreeOn_free V)
    have := PresheafOfModules.epi_of_surjective fun U ↦ (h U.unop).2
    have := PresheafOfModules.mono_of_injective fun U ↦ (h U.unop).1
    exact isIso_of_mono_of_epi _) M

end

end ComparisonTheorems.GeometricCanonicalBasis
