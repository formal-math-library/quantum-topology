import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompositionStalk
import Canon.Lemmas.LanglandsSatake.InverseImage.SheafTmul

/-!
# Composition of inverse images of D-modules

For `f : X ⟶ Y` and `g : Y ⟶ Z` the inverse image `D_{X→Y} ⊗ f⁻¹(D_{Y→Z} ⊗ g⁻¹M)` is the inverse
image along `f ≫ g`, by `φ ⊗ (ψ ⊗ m) ↦ φψ ⊗ m`. These isomorphisms are associative, and two
factorisations of one morphism give isomorphic inverse images.

## Main definitions

* `LanglandsSatake.transferPullbackCompIso`
* `LanglandsSatake.transferPullbackCongr`

## Main results

* `LanglandsSatake.transferPullbackCompIso_hom_sheafTmul`
* `LanglandsSatake.transferPullbackCompIso_assoc`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
open ClassicalLanglands.RelativeBimodule (Nhds)

namespace LanglandsSatake

variable {k : Type u} [Field k] {W X Y Z : Over (Spec (CommRingCat.of k))}

/-- Inverse images along equal morphisms are isomorphic. -/
def transferPullbackCongr {f f' : X ⟶ Y} (e : f = f') :
    (transferBimodule f).sheafTensorOnSheaves ≅ (transferBimodule f').sheafTensorOnSheaves :=
  eqToIso (congrArg (fun h => (transferBimodule h).sheafTensorOnSheaves) e)

/-- Congruences compose. -/
@[simp]
theorem transferPullbackCongr_trans {f f' f'' : X ⟶ Y} (e : f = f') (e' : f' = f'') :
    transferPullbackCongr e ≪≫ transferPullbackCongr e' = transferPullbackCongr (e.trans e') := by
  subst e e'
  exact Iso.trans_refl _

/-- The congruence of an equation of a morphism with itself is the identity. -/
@[simp]
theorem transferPullbackCongr_refl (f : X ⟶ Y) :
    transferPullbackCongr (rfl : f = f) = Iso.refl _ := rfl

variable [CharZero k] (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth Y.hom] [Smooth Z.hom]

/-- **Inverse images of D-modules compose.** -/
def transferPullbackCompIso :
    (transferBimodule g).sheafTensorOnSheaves ⋙ (transferBimodule f).sheafTensorOnSheaves ≅
      (transferBimodule (f ≫ g)).sheafTensorOnSheaves :=
  sheafTensorCompIso (transferBimodule f) (transferBimodule g) (transferBimoduleComp f g)
    (transferComposition f g) (isBimoduleMap_transferComposition f g)
    (bijective_rightStalkMap_transferComposition f g)

/-- **The composition sends `φ ⊗ (ψ ⊗ m)` to `φψ ⊗ m`.** -/
theorem transferPullbackCompIso_hom_sheafTmul
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens}
    (V : Nhds f.left.base U) (V' : Nhds g.left.base V.1)
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) (m : M.val.obj (op V'.1)) :
    ((transferPullbackCompIso f g).hom.app M).val.app (op U)
        (sheafTmul (transferBimodule f) V φ (sheafTmul (transferBimodule g) V' ψ m)) =
      sheafTmul (transferBimodule (f ≫ g)) (M := M.val)
        ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩ (composePairing f g V φ ψ) m := by
  refine (sheafTensorCompIso_hom_sheafTmul (transferBimodule f) (transferBimodule g)
    (transferBimoduleComp f g) (transferComposition f g) (isBimoduleMap_transferComposition f g)
    (bijective_rightStalkMap_transferComposition f g) V V' φ ψ m).trans ?_
  exact congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val)
    ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩ z m) (transferCompositionApp_tmul f g V φ ψ)

omit [CharZero k] [Smooth Y.hom] in
/-- The congruence sends `φ ⊗ m` to the same operator tensored with `m`. -/
theorem transferPullbackCongr_hom_sheafTmul {f f' : X ⟶ Y} (e : f = f')
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {U : X.left.Opens}
    (V : Nhds f.left.base U) (φ : (transferBimodule f).carrier.obj (op U))
    (m : M.val.obj (op V.1)) :
    ((transferPullbackCongr e).hom.app M).val.app (op U)
        (sheafTmul (transferBimodule f) (M := M.val) V φ m) =
      sheafTmul (transferBimodule f') (M := M.val) ⟨V.1, e ▸ V.2⟩
        ((e ▸ φ : (transferBimodule f').carrier.obj (op U))) m := by
  subst e
  rfl

omit [CharZero k] [Smooth Y.hom] [Smooth Z.hom] in
/-- The bimodule map of a composition on an elementary tensor. -/
theorem transferComposition_app_tmul {U : X.left.Opens} (V : Nhds f.left.base U)
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    (transferComposition f g).app (op U)
        ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ) =
      composeOperators (f := f) (g := g) V.2 φ ψ :=
  transferCompositionApp_tmul f g V φ ψ

omit [CharZero k] [Smooth Y.hom] [Smooth Z.hom] in
/-- Composition of operators along three maps is associative. -/
theorem composePairing_assoc (h : Z ⟶ W) {U : X.left.Opens} (V : Nhds f.left.base U)
    (V' : Nhds g.left.base V.1) (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1))
    (χ : (transferBimodule h).carrier.obj (op V'.1)) :
    (transferComposition (f ≫ g) h).app (op U) ((transferBimodule (f ≫ g)).tmul
        (M := (transferBimodule h).carrier) ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩
        ((transferComposition f g).app (op U)
          ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ)) χ) =
      (transferComposition f (g ≫ h)).app (op U) ((transferBimodule f).tmul
        (M := (transferBimodule (g ≫ h)).carrier) V φ ((transferComposition g h).app (op V.1)
          ((transferBimodule g).tmul (M := (transferBimodule h).carrier) V' ψ χ))) := by
  rw [transferComposition_app_tmul f g V φ ψ, transferComposition_app_tmul g h V' ψ χ]
  refine (transferComposition_app_tmul (f ≫ g) h ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩
    (composeOperators (f := f) (g := g) V.2 φ ψ) χ).trans ?_
  refine Eq.trans ?_ (transferComposition_app_tmul f (g ≫ h) V φ
    (composeOperators (f := g) (g := h) V'.2 ψ χ)).symm
  refine OperatorSetting.operators_ext fun p n => ?_
  exact (composeOperators_apply_of_le (f := f) (g := g ≫ h) V.2 φ
    (composeOperators (f := g) (g := h) V'.2 ψ χ) p
    (V := V.1 ⊓ g.left ⁻¹ᵁ (V'.1 ⊓ h.left ⁻¹ᵁ p.1.1)) inf_le_left (fun y hy => hy.2.2)
    (fun y hy => ⟨V.2 (p.2.1 hy), V'.2 (V.2 (p.2.1 hy)), p.2.2 hy⟩) n).symm

/-- **Composition of inverse images is associative.** -/
theorem transferPullbackCompIso_assoc (h : Z ⟶ W) [Smooth W.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    (transferBimodule f).sheafTensorOnSheaves.map ((transferPullbackCompIso g h).hom.app M) ≫
        (transferPullbackCompIso f (g ≫ h)).hom.app M =
      (transferPullbackCompIso f g).hom.app ((transferBimodule h).sheafTensorOnSheaves.obj M) ≫
        (transferPullbackCompIso (f ≫ g) h).hom.app M ≫
          (transferPullbackCongr (Category.assoc f g h)).hom.app M := by
  have e := sheafTensorCompIso_assoc (transferBimodule f) (transferBimodule g) (transferBimodule h)
    (transferBimoduleComp f g) (transferComposition f g) (isBimoduleMap_transferComposition f g)
    (bijective_rightStalkMap_transferComposition f g)
    (transferBimoduleComp g h) (transferComposition g h) (isBimoduleMap_transferComposition g h)
    (bijective_rightStalkMap_transferComposition g h)
    (transferBimoduleComp f (g ≫ h)) (transferComposition f (g ≫ h))
    (isBimoduleMap_transferComposition f (g ≫ h))
    (bijective_rightStalkMap_transferComposition f (g ≫ h))
    (transferComposition (f ≫ g) h) (isBimoduleMap_transferComposition (f ≫ g) h)
    (bijective_rightStalkMap_transferComposition (f ≫ g) h)
    (fun U V V' t s r => composePairing_assoc f g h V V' t s r) M
  have h₂ : transferPullbackCompIso f (g ≫ h) =
      sheafTensorCompIso (transferBimodule f) (transferBimoduleComp g h)
        (transferBimoduleComp f (g ≫ h)) (transferComposition f (g ≫ h))
        (isBimoduleMap_transferComposition f (g ≫ h))
        (bijective_rightStalkMap_transferComposition f (g ≫ h)) := rfl
  have h₄ : transferPullbackCompIso (f ≫ g) h =
      sheafTensorCompIso (transferBimoduleComp f g) (transferBimodule h)
        (transferBimoduleComp f (g ≫ h))
        (transferComposition (f ≫ g) h) (isBimoduleMap_transferComposition (f ≫ g) h)
        (bijective_rightStalkMap_transferComposition (f ≫ g) h) := rfl
  have hc : (transferPullbackCongr (Category.assoc f g h)).hom.app M = 𝟙 _ := rfl
  rw [hc]
  erw [Category.comp_id]
  rw [h₂, h₄]
  exact e

end LanglandsSatake

end
