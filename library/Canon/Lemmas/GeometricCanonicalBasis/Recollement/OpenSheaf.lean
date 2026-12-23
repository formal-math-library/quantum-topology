import Canon.Lemmas.GeometricCanonicalBasis.Restriction

/-!
# Direct images of sheaves from an open subscheme

The direct image of sheaves of `ℚ̄_ℓ`-modules from an open subscheme is fully faithful.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X) [WeaklyEtale j] [Mono j]

set_option backward.isDefEq.respectTransparency false in
/-- A scheme over an open subscheme is its own restriction to the open subscheme. -/
instance (W : U.ProEt) : IsIso ((proEtMapAdjunction j).unit.app W) := by
  let f := proEtBaseChangeFst j ((proEtMap j).obj W)
  have h : ((proEtMapAdjunction j).unit.app W).left ≫ f = 𝟙 W.left := pullback.lift_fst _ _ _
  have : Mono f := inferInstanceAs (Mono (pullback.fst _ j))
  have : IsIso ((Scheme.ProEt.forget U ⋙ Over.forget U).map ((proEtMapAdjunction j).unit.app W)) :=
    ⟨f, h, (cancel_mono f).1 ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) h).trans
      ((Category.comp_id f).trans (Category.id_comp f).symm)))⟩
  exact isIso_of_reflects_iso _ (Scheme.ProEt.forget U ⋙ Over.forget U)

instance isIso_counit_restriction : IsIso (restrictionPushforwardAdjunction ℓ j).counit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M ↦ ?_
  have : IsIso ((SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _).map
      ((restrictionPushforwardAdjunction ℓ j).counit.app M)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun W ↦ ?_
    exact inferInstanceAs (IsIso (M.val.presheaf.map ((proEtMapAdjunction j).unit.app W.unop).op))
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _)

instance full_pushforward_of_mono : (AdicSheaf.pushforward ℓ j).Full :=
  (restrictionPushforwardAdjunction ℓ j).fullyFaithfulROfIsIsoCounit.full

instance faithful_pushforward_of_mono : (AdicSheaf.pushforward ℓ j).Faithful :=
  (restrictionPushforwardAdjunction ℓ j).fullyFaithfulROfIsIsoCounit.faithful

end ComparisonTheorems.GeometricCanonicalBasis
