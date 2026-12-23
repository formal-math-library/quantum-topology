import Canon.Lemmas.GeometricCanonicalBasis.LocalBasis
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# Restriction of sheaves along weakly étale morphisms

Let `h : V ⟶ X` be a weakly étale morphism. Schemes that are weakly étale over `V` are weakly étale
over `X`, and the inverse image of a sheaf of `ℚ̄_ℓ`-modules along `h` is its restriction to them.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Morphisms of the pro-étale site are morphisms of schemes. -/
theorem proEt_hom_ext {X : Scheme.{u}} {U V : X.ProEt} {f g : U ⟶ V} (h : f.left = g.left) :
    f = g :=
  (Scheme.ProEt.forget X).map_injective (Over.OverMorphism.ext h)

variable (ℓ : ℕ) [Fact ℓ.Prime] {V X : Scheme.{u}} (h : V ⟶ X) [WeaklyEtale h]

set_option backward.isDefEq.respectTransparency false in
/-- A weakly étale scheme over `V` is a weakly étale scheme over `X`. -/
noncomputable def proEtMap : V.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.map (P := @WeaklyEtale) ⊤ ‹_›

set_option backward.isDefEq.respectTransparency false in
/-- The composition with a weakly étale morphism is left adjoint to the base change along it. -/
noncomputable def proEtMapAdjunction : proEtMap h ⊣ proEtBaseChange h :=
  MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ h ‹_› trivial

set_option backward.isDefEq.respectTransparency false in
instance : PreservesLimitsOfShape WalkingCospan (proEtMap h) := by
  have : PreservesLimitsOfShape WalkingCospan
      (proEtMap h ⋙ Scheme.ProEt.forget X ⋙ Over.forget X) :=
    inferInstanceAs (PreservesLimitsOfShape _ (Scheme.ProEt.forget V ⋙ Over.forget V))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.ProEt.forget X ⋙ Over.forget X)

set_option backward.isDefEq.respectTransparency false in
instance : (proEtMap h).IsContinuous (Scheme.ProEt.topology V) (Scheme.ProEt.topology X) := by
  refine Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ fun U R hR ↦ ?_
  obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hR ⊢
  simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR ⊢
  exact hR

/-- The functions on a weakly étale scheme over `V` are those on the same scheme over `X`. -/
noncomputable def coefficientRestriction : coefficientSheaf ℓ V ⟶
    ((proEtMap h).sheafPushforwardContinuous RingCat.{u + 1} (Scheme.ProEt.topology V)
      (Scheme.ProEt.topology X)).obj (coefficientSheaf ℓ X) :=
  𝟙 (coefficientSheaf ℓ V)

/-- The restriction of sheaves of `ℚ̄_ℓ`-modules along a weakly étale morphism. -/
noncomputable def AdicSheaf.restriction : AdicSheaf ℓ X ⥤ AdicSheaf ℓ V :=
  SheafOfModules.pushforward (coefficientRestriction ℓ h)

/-- The restriction along a weakly étale morphism is left adjoint to the direct image. -/
noncomputable def restrictionPushforwardAdjunction :
    AdicSheaf.restriction ℓ h ⊣ AdicSheaf.pushforward ℓ h := by
  refine SheafOfModules.pushforwardPushforwardAdj (proEtMapAdjunction h) _ _ ?_ ?_
  · rfl
  · ext U s
    have h₁ : ((proEtMapAdjunction h).unit.app U.unop).left ≫
        proEtBaseChangeFst h ((proEtMap h).obj U.unop) = 𝟙 _ := pullback.lift_fst _ _ _
    exact ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦
      congrArg s.down.1 (congrArg (fun f ↦ f.base.hom x) h₁)))

/-- The inverse image along a weakly étale morphism is the restriction. -/
noncomputable def restrictionIsoPullback : AdicSheaf.restriction ℓ h ≅ AdicSheaf.pullback ℓ h :=
  (restrictionPushforwardAdjunction ℓ h).leftAdjointUniq
    (AdicSheaf.pullbackPushforwardAdjunction ℓ h)

instance : (AdicSheaf.restriction ℓ h).IsRightAdjoint :=
  isRightAdjoint_sheafPushforward _

instance : (AdicSheaf.pullback ℓ h).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (restrictionIsoPullback ℓ h)

variable {ℓ} {F : AdicSheaf ℓ X} {I : Type (u + 1)} [Fintype I]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a sheaf along a weakly étale morphism is free of finite rank if and only if
the sheaf has a local basis. -/
theorem nonempty_restriction_iso_free_iff (W : X.ProEt) :
    Nonempty ((AdicSheaf.restriction ℓ W.hom).obj F ≅ SheafOfModules.free I) ↔
      ∃ e : I → F.val.obj (op W), IsLocalBasis e := by
  rw [nonempty_iso_free_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let T : W.left.ProEt := Scheme.ProEt.mk (𝟙 W.left)
    let a : W ⟶ (proEtMap W.hom).obj T := MorphismProperty.Over.homMk (𝟙 W.left)
      ((Category.id_comp _).trans (Category.id_comp _)) trivial
    refine ⟨fun i ↦ F.val.restrictₛₗ a.op ((s i).eval (op T)), fun W' g ↦ ?_⟩
    have hg : g.left ≫ W.hom = W'.hom := Over.w g.hom
    have : WeaklyEtale (g.left ≫ W.hom) := hg ▸ (inferInstance : WeaklyEtale W'.hom)
    have : WeaklyEtale g.left := .of_comp g.left W.hom
    let W'' : W.left.ProEt := Scheme.ProEt.mk g.left
    let b : W' ≅ (proEtMap W.hom).obj W'' :=
      MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hg)
    let t : W'' ⟶ T := MorphismProperty.Over.homMk g.left (Category.comp_id _) trivial
    have h (i : I) : F.val.restrictₛₗ g.op (F.val.restrictₛₗ a.op ((s i).eval (op T))) =
        F.val.restrictₛₗ b.hom.op ((s i).eval (op W'')) := by
      have h₁ : g ≫ a = b.hom ≫ (proEtMap W.hom).map t :=
        proEt_hom_ext ((Category.comp_id g.left).trans (Category.id_comp g.left).symm)
      refine (F.val.map_comp_apply a.op g.op _).symm.trans
        ((F.val.congr_map_apply (congrArg Quiver.Hom.op h₁) _).trans
          ((F.val.map_comp_apply ((proEtMap W.hom).map t).op b.hom.op _).trans ?_))
      exact congrArg (F.val.map b.hom.op) ((s i).2 t.op)
    simp only [h]
    exact (bijective_restrict_iff b _).2 (hs (op W''))
  · let a (U : W.left.ProEt) : (proEtMap W.hom).obj U ⟶ W :=
      MorphismProperty.Over.homMk U.hom rfl trivial
    refine ⟨fun i ↦ PresheafOfModules.sectionsMk (fun U ↦ F.val.restrictₛₗ (a U.unop).op (e i))
      fun U U' f ↦ ?_, fun U ↦ he (a U.unop)⟩
    have h₁ : (proEtMap W.hom).map f.unop ≫ a U.unop = a U'.unop :=
      proEt_hom_ext (Over.w f.unop.hom)
    exact (F.val.map_comp_apply (a U.unop).op ((proEtMap W.hom).map f.unop).op (e i)).symm.trans
      (F.val.congr_map_apply (congrArg Quiver.Hom.op h₁) _)

end ComparisonTheorems.GeometricCanonicalBasis
