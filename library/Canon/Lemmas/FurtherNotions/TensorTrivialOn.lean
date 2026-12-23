import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Tensor products of modules that are trivial on an open

If two modules on a scheme are isomorphic to the structure sheaf on an open `U`, so is the sheaf
associated with their tensor product: the presheaf `V ↦ M(V) ⊗ N(V)` is the structure sheaf on the
opens in `U`, and the map to the associated sheaf is locally bijective.

## Main results

* `FurtherNotions.nonempty_restrict_tensor_iso_unit`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules
open scoped TensorProduct

namespace FurtherNotions

variable {X : Scheme.{u}} {U : X.Opens}

/-- Functions on an open of an open subscheme act on the restricted module as on the module. -/
theorem smul_restrict_ι {L : X.Modules} (W : U.toScheme.Opens) (r : Γ(U.toScheme, W))
    (x : Γ(L.restrict U.ι, W)) : (show Γ(L, U.ι ''ᵁ W) from r • x) =
      (show Γ(X, U.ι ''ᵁ W) from r) • (show Γ(L, U.ι ''ᵁ W) from x) :=
  congrArg (· • (show Γ(L, U.ι ''ᵁ W) from x))
    (ConcreteCategory.congr_hom (congrArg Iso.inv (U.ι_appIso W)) r)

/-- Sections of a module that is trivial on `U` are functions. -/
noncomputable def sectionsEquiv {L : X.Modules}
    (φ : L.restrict U.ι ≅ (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))
    (W : U.toScheme.Opens) : Γ(L, U.ι ''ᵁ W) ≃ₗ[Γ(X, U.ι ''ᵁ W)] Γ(X, U.ι ''ᵁ W) where
  toFun := φ.hom.app W
  invFun := φ.inv.app W
  map_add' := map_add _
  map_smul' r y := (congrArg (φ.hom.app W) (smul_restrict_ι W r y).symm).trans
    (φ.hom.app_smul (show Γ(U.toScheme, W) from r) y)
  left_inv y := ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f W) φ.hom_inv_id) y
  right_inv y := ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f W) φ.inv_hom_id) y

/-- The tensor product of two modules that are trivial on `U` is trivial on `U`. -/
theorem nonempty_restrict_tensor_iso_unit {L M : X.Modules}
    (φ : L.restrict U.ι ≅ (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))
    (φ' : M.restrict U.ι ≅ (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules)) :
    Nonempty (Scheme.Modules.restrict (X := U.toScheme)
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (MonoidalCategory.tensorObj (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
          L.val M.val)) U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let P := MonoidalCategory.tensorObj
    (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) L.val M.val
  let Q : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
  let O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let η := Functor.whiskerLeft U.ι.opensFunctor.op
    (toSheafify (Opens.grothendieckTopology X) P.presheaf)
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology U) η :=
    Presheaf.isLocallyInjective_whisker _ (Opens.grothendieckTopology X) _ _
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology U) η :=
    Presheaf.isLocallySurjective_whisker _ (Opens.grothendieckTopology X) _ _
  let b (W : U.toScheme.Opens) : Γ(X, U.ι ''ᵁ W) ≃ₗ[Γ(X, U.ι ''ᵁ W)] P.obj (op (U.ι ''ᵁ W)) :=
    (TensorProduct.lid _ _).symm.trans
      (TensorProduct.congr (sectionsEquiv φ W) (sectionsEquiv φ' W)).symm
  have res {K : X.Modules} (e : K.restrict U.ι ≅ O) {W W' : U.toScheme.Opensᵒᵖ} (i : W ⟶ W')
      (y : Γ(O, W.unop)) : e.inv.app W'.unop (O.presheaf.map i y) =
        K.presheaf.map (U.ι.opensFunctor.op.map i) (e.inv.app W.unop y) :=
    ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality i) y
  let β : O.presheaf ≅ U.ι.opensFunctor.op ⋙ P.presheaf :=
    NatIso.ofComponents (fun W => (b W.unop).toAddEquiv.toAddCommGrpIso) fun {W W'} i => by
      ext r
      exact congrArg₂ (fun (m : Γ(L, U.ι ''ᵁ W'.unop)) (n : Γ(M, U.ι ''ᵁ W'.unop)) =>
          m ⊗ₜ[Γ(X, U.ι ''ᵁ W'.unop)] n)
        ((congrArg _ (map_one (U.toScheme.presheaf.map i).hom).symm).trans (res φ i _)) (res φ' i r)
  let f : (⟨O.presheaf, O.isSheaf⟩ : Sheaf (Opens.grothendieckTopology U) Ab) ⟶
    ⟨(Q.restrict U.ι).presheaf, (Q.restrict U.ι).isSheaf⟩ := ⟨β.hom ≫ η⟩
  have : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1
    ⟨Presheaf.isLocallyInjective_comp _ β.hom η, Presheaf.isLocallySurjective_comp _ β.hom η⟩
  let ψ : O ⟶ Q.restrict U.ι := ⟨PresheafOfModules.homMk (β.hom ≫ η) fun W r m =>
    (congrArg (η.app W) ((b W.unop).map_smul r m)).trans
      (((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
        (op (U.ι ''ᵁ W.unop))).hom.map_smul _ _).trans
          (smul_restrict_ι (L := Q) W.unop r ((β.hom ≫ η).app W m)).symm)⟩
  have : IsIso ((toPresheaf _).map ψ) := (sheafToPresheaf _ _).map_isIso f
  have : IsIso ψ := isIso_of_reflects_iso ψ (toPresheaf _)
  exact ⟨(asIso ψ).symm⟩

end FurtherNotions
