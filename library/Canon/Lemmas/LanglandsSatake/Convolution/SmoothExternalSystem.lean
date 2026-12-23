import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesProduct
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothIdentitySections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Generated
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorPullback

/-!
# External products of D-modules along smooth maps form a system

The inverse image of `M ⊠ N` along a product of two maps is the external product of the inverse
images, by `1 ⊗ (m ⊠ n) ↦ (1 ⊗ m) ⊠ (1 ⊗ n)`. As these sections generate, this comparison is
natural and compatible with identities and composites, so external products of D-modules on
smooth spaces are an exact system over the inverse images along smooth maps.

## Main definitions

* `LanglandsSatake.externalPullbackHom`: the comparison.
* `LanglandsSatake.smoothExternalSystem`: the system.

## Main results

* `LanglandsSatake.carries_theta`, `LanglandsSatake.isPairingPullback_theta`,
  `LanglandsSatake.isIso_theta`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {A B C D X Y X' Y' : Over (Spec (CommRingCat.of k))}

section Comparison

variable [Smooth B.hom] [Smooth C.hom]

/-- The comparison along a composite takes `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem isPullbackComposition_compareIso (f : A ⟶ B) (g : B ⟶ C) {h : A ⟶ C} (e : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf C)) :
    IsPullbackComposition e M ((transferPullbackCompareIso f g e).hom.app M) := by
  subst e
  intro W V m hW hW'
  rw [transferPullbackCompareIso_hom, NatTrans.comp_app, transferPullbackCongr_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  let μ := transferPullbackCompIso f g
  have key : (μ.hom.app M).val.app (op W) (transferUnitOn f _ hW'
      (transferUnitOn g M le_rfl m)) = transferUnitOn (f ≫ g) M hW m :=
    (transferPullbackCompIso_hom_sheafTmul f g ⟨_, hW'⟩ ⟨V, le_rfl⟩
      (pullbackOperator f W) (pullbackOperator g (g.left ⁻¹ᵁ V)) m).trans
        (congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val) ⟨V, hW⟩ z m)
          (composeOperators_pullbackOperator hW'))
  refine (congrArg ((μ.inv.app M).val.app (op W)) key.symm).trans ?_
  exact congrArg (fun a => a.val.app (op W) (transferUnitOn f _ hW'
    (transferUnitOn g M le_rfl m))) (μ.hom_inv_id_app M)

/-- Its inverse takes `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
theorem compareIso_inv_transferUnitOn (f : A ⟶ B) (g : B ⟶ C) {h : A ⟶ C} (e : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf C)) {W : A.left.Opens} {V : C.left.Opens}
    (m : DSections M V) (hW : W ≤ h.left ⁻¹ᵁ V) (hW' : W ≤ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V)) :
    ((transferPullbackCompareIso f g e).inv.app M).val.app (op W)
        (transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)) =
      transferUnitOn h M hW m := by
  refine (congrArg (((transferPullbackCompareIso f g e).inv.app M).val.app (op W))
    (isPullbackComposition_compareIso f g e M W V m hW hW').symm).trans ?_
  exact congrArg (fun a => a.val.app (op W) (transferUnitOn h M hW m))
    ((transferPullbackCompareIso f g e).hom_inv_id_app M)

/-- **The comparison of a commutative square** takes `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
theorem carries_compareSquare [Smooth D.hom] (r : A ⟶ B) (s : B ⟶ C) (t : A ⟶ D) (v : D ⟶ C)
    {h : A ⟶ C} (e : r ≫ s = h) (e' : t ≫ v = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf C)) {V : C.left.Opens} (m : DSections M V) :
    Carries r ((transferPullbackCompareIso r s e).inv.app M ≫
        (transferPullbackCompareIso t v e').hom.app M)
      (transferUnitOn s M le_rfl m)
      (transferUnitOn t (transferPullback v M) le_rfl (transferUnitOn v M le_rfl m)) := by
  have hh : r.left ⁻¹ᵁ (s.left ⁻¹ᵁ V) ≤ h.left ⁻¹ᵁ V := by subst e; exact le_rfl
  have hv : r.left ⁻¹ᵁ (s.left ⁻¹ᵁ V) ≤ t.left ⁻¹ᵁ (v.left ⁻¹ᵁ V) := by subst e'; exact hh
  refine ⟨hv, ?_⟩
  refine (congrArg (((transferPullbackCompareIso t v e').hom.app M).val.app (op _))
    (compareIso_inv_transferUnitOn r s e M m hh le_rfl)).trans ?_
  refine (isPullbackComposition_compareIso t v e' M _ V m hh hv).trans ?_
  exact (restrict_transferUnitOn t _ le_rfl hv _).symm

end Comparison

omit [CharZero k] in
/-- A map before a carried section. -/
theorem Carries.map_comp {f : A ⟶ B} {E₀ E : SheafOfModules.{u} (differentialOperatorSheaf B)}
    (a : E₀ ⟶ E) {E' : SheafOfModules.{u} (differentialOperatorSheaf A)}
    {α : (modulePullback f).obj E ⟶ E'} {V : B.left.Opens} {s : DSections E₀ V}
    {V' : A.left.Opens} {s' : DSections E' V'} (h : Carries f α (a.val.app (op V) s) s') :
    Carries f ((modulePullback f).map a ≫ α) s s' := by
  obtain ⟨hV, e⟩ := h
  exact ⟨hV, (congrArg (α.val.app (op (f.left ⁻¹ᵁ V)))
    (map_transferUnitOn f a le_rfl s)).trans e⟩

section Product

variable [Smooth X.hom] [Smooth Y.hom] [Smooth X'.hom] [Smooth Y'.hom] [Smooth (X ⨯ Y).hom]
  [Smooth (X' ⨯ Y').hom]

/-- Maps out of the inverse image of `M ⊠ N` agree if they carry every `m ⊠ n` alike. -/
theorem externalPullback_hom_ext {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {F : A ⟶ X ⨯ Y}
    {E : SheafOfModules.{u} (differentialOperatorSheaf A)}
    {α β : (modulePullback F).obj (((externalProduct X Y).obj M).obj N) ⟶ E}
    (h : ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
      ∃ (V' : A.left.Opens) (s : DSections E V'),
        Carries F α ((externalPairing X Y M N).app U V m n) s ∧
          Carries F β ((externalPairing X Y M N).app U V m n) s) : α = β :=
  Carries.hom_ext (isGeneratedBy_externalPairing X Y M N)
    fun _ ⟨⟨U, m⟩, _, ⟨V, n⟩, _, e⟩ => e ▸ h U V m n

omit [CharZero k] in
/-- Isomorphisms of two modules give one of their tensor products. -/
private theorem isIso_tensorOverFunctionsMap {Z : Over (Spec (CommRingCat.of k))}
    {M N M' N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (α : M ≅ M') (β : N ≅ N') :
    IsIso (tensorOverFunctionsMap α.hom β.hom) := by
  let single₀ := HomologicalComplex.single
    (SheafOfModules.{u} (differentialOperatorSheaf Z)) (ComplexShape.up ℤ) 0
  have : IsIso ((show (single₀.obj M, single₀.obj N) ⟶ (single₀.obj M', single₀.obj N') from
      (single₀.map α.hom, single₀.map β.hom))) :=
    ((single₀.mapIso α).prod (single₀.mapIso β)).isIso_hom
  dsimp only [tensorOverFunctionsMap]
  exact inferInstanceAs (IsIso ((bidifferentialBimodule Z).sheafTensorOnSheaves.map
    ((HomologicalComplex.eval _ (ComplexShape.up ℤ) 0).map ((externalTensor Z).map _))))

/-- Isomorphisms of the inverse images of two modules give one of the inverse image of their tensor
product, multiplying what they carry. -/
theorem exists_tensorPullbackHom {Z Z' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [Smooth Z'.hom] (F : Z' ⟶ Z) {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {M' N' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
    (α : (modulePullback F).obj M ≅ M') (β : (modulePullback F).obj N ≅ N') :
    ∃ θ : (modulePullback F).obj (tensorOverFunctions M N) ⟶ tensorOverFunctions M' N',
      IsIso θ ∧ ∀ {U : Z.left.Opens} (a : DSections M U) (b : DSections N U) {U' : Z'.left.Opens}
        (a' : DSections M' U') (b' : DSections N' U'), Carries F α.hom a a' →
          Carries F β.hom b b' →
            Carries F θ (sectionTensor M N U a b) (sectionTensor M' N' U' a' b') := by
  obtain ⟨e, he⟩ := exists_tensorPullbackIso F M N
  let τ := tensorOverFunctionsMap (M := ClassicalLanglands.transferPullback F M)
    (N := ClassicalLanglands.transferPullback F N) α.hom β.hom
  have : IsIso τ := isIso_tensorOverFunctionsMap (M := ClassicalLanglands.transferPullback F M)
    (N := ClassicalLanglands.transferPullback F N) α β
  refine ⟨e.hom ≫ τ, inferInstance, fun {U} a b {U'} a' b' ha hb => ?_⟩
  obtain ⟨hU, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  obtain ⟨_, h⟩ := Carries.postcomp (f := F) (α := e.hom) (s := sectionTensor M N U a b)
    ⟨le_rfl, (he U a b).trans (restrictDSection_self _ _ _).symm⟩ τ
  refine ⟨hU, h.trans ((restrictDSection_self _ _ _).trans ?_)⟩
  refine (tensorOverFunctionsMap_sectionTensor (M := ClassicalLanglands.transferPullback F M)
    (N := ClassicalLanglands.transferPullback F N) α.hom β.hom _ _).trans ?_
  exact (congrArg₂ (fun p q => sectionTensor M' N' _ p q) ea eb).trans
    (sectionTensor_restrict hU a' b')

/-- The sections of a factor, restricted, are carried by the comparison of a square. -/
theorem carries_restrict_compareSquare [Smooth B.hom] [Smooth C.hom] [Smooth D.hom] (r : A ⟶ B)
    (s : B ⟶ C) (t : A ⟶ D) (v : D ⟶ C) {h : A ⟶ C} (e : r ≫ s = h) (e' : t ≫ v = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf C)) {V : C.left.Opens} (m : DSections M V)
    {W : B.left.Opens} (hW : W ≤ s.left ⁻¹ᵁ V) {W' : A.left.Opens}
    (hW' : W' ≤ t.left ⁻¹ᵁ (v.left ⁻¹ᵁ V)) (hWW' : r.left ⁻¹ᵁ W ≤ W') :
    Carries r ((transferPullbackCompareIso r s e).symm.app M ≪≫
        (transferPullbackCompareIso t v e').app M).hom
      (restrictDSection _ hW (transferUnitOn s M le_rfl m))
      (restrictDSection _ hW'
        (transferUnitOn t (transferPullback v M) le_rfl (transferUnitOn v M le_rfl m))) := by
  refine ⟨hWW', ?_⟩
  rw [transferUnitOn_restrict, restrictDSection_restrictDSection]
  exact (carries_compareSquare r s t v e e' M m).app _ _

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth X'.hom] [Smooth Y'.hom]
  [Smooth (X ⨯ Y).hom] [Smooth (X' ⨯ Y').hom] in
/-- An isomorphism carrying a family of sections, for equal modules. -/
theorem exists_carries_of_eq {F : A ⟶ B} {E E₀ : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {E' E₀' : SheafOfModules.{u} (differentialOperatorSheaf A)} (hE : E = E₀) (hE' : E' = E₀')
    {P Q : Type*} {R : P → Type*} {S : Q → Type*} {W : P → Q → B.left.Opens}
    {W' : P → Q → A.left.Opens} {s : ∀ U V, R U → S V → DSections E (W U V)}
    {s₀ : ∀ U V, R U → S V → DSections E₀ (W U V)}
    {s' : ∀ U V, R U → S V → DSections E' (W' U V)}
    {s₀' : ∀ U V, R U → S V → DSections E₀' (W' U V)}
    (hs : ∀ U V m n, HEq (s U V m n) (s₀ U V m n))
    (hs' : ∀ U V m n, HEq (s' U V m n) (s₀' U V m n))
    (h : ∃ θ : (modulePullback F).obj E₀ ⟶ E₀', IsIso θ ∧
      ∀ U V m n, Carries F θ (s₀ U V m n) (s₀' U V m n)) :
    ∃ θ : (modulePullback F).obj E ⟶ E', IsIso θ ∧
      ∀ U V m n, Carries F θ (s U V m n) (s' U V m n) := by
  subst hE hE'
  obtain ⟨θ, hθ, h⟩ := h
  refine ⟨θ, hθ, fun U V m n => ?_⟩
  rw [eq_of_heq (hs U V m n), eq_of_heq (hs' U V m n)]
  exact h U V m n

/-- An isomorphism of tensor products of inverse images, fixed on the paired sections. -/
theorem exists_tensorPairedHom (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback F).obj ((tensorModules (X ⨯ Y)).obj
        ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M,
          (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N)) ⟶
        (tensorModules (X' ⨯ Y')).obj
          ((transferBimodule (prod.fst : X' ⨯ Y' ⟶ X')).sheafTensorOnSheaves.obj
              ((modulePullback f).obj M),
            (transferBimodule (prod.snd : X' ⨯ Y' ⟶ Y')).sheafTensorOnSheaves.obj
              ((modulePullback g).obj N)),
      IsIso θ ∧ ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries F θ ((pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
            (transferUnit (prod.snd : X ⨯ Y ⟶ Y) N)).app U V m n)
          ((pairingOfMaps (transferUnit (prod.fst : X' ⨯ Y' ⟶ X') ((modulePullback f).obj M))
              (transferUnit (prod.snd : X' ⨯ Y' ⟶ Y') ((modulePullback g).obj N))).app
            (f.left ⁻¹ᵁ U) (g.left ⁻¹ᵁ V) (transferUnitOn f M le_rfl m)
            (transferUnitOn g N le_rfl n)) := by
  obtain ⟨θ, hθ, h⟩ := exists_tensorPullbackHom F
    ((transferPullbackCompareIso F prod.fst hf.symm).symm.app M ≪≫
      (transferPullbackCompareIso (prod.fst : X' ⨯ Y' ⟶ X') f rfl).app M)
    ((transferPullbackCompareIso F prod.snd hg.symm).symm.app N ≪≫
      (transferPullbackCompareIso (prod.snd : X' ⨯ Y' ⟶ Y') g rfl).app N)
  refine ⟨θ, hθ, fun U V m n => ?_⟩
  obtain ⟨hU, -⟩ := id (carries_compareSquare F prod.fst prod.fst f hf.symm rfl M m)
  obtain ⟨hV, -⟩ := id (carries_compareSquare F prod.snd prod.snd g hg.symm rfl N n)
  have hle : F.left ⁻¹ᵁ ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V) ≤
      (prod.fst : X' ⨯ Y' ⟶ X').left ⁻¹ᵁ (f.left ⁻¹ᵁ U) ⊓ (prod.snd : X' ⨯ Y' ⟶ Y').left ⁻¹ᵁ (g.left ⁻¹ᵁ V) :=
    fun x hx => ⟨hU hx.1, hV hx.2⟩
  exact h _ _ _ _
    (carries_restrict_compareSquare F prod.fst prod.fst f hf.symm rfl M m inf_le_left inf_le_left hle)
    (carries_restrict_compareSquare F prod.snd prod.snd g hg.symm rfl N n inf_le_right inf_le_right
      hle)

/-- The inverse image of an external product has an isomorphism fixed on the sections `m ⊠ n`. -/
theorem exists_externalPullbackHom (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback F).obj (((externalProduct X Y).obj M).obj N) ⟶
        ((externalProduct X' Y').obj ((modulePullback f).obj M)).obj ((modulePullback g).obj N),
      IsIso θ ∧ ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries F θ ((externalPairing X Y M N).app U V m n)
          ((externalPairing X' Y' _ _).app (f.left ⁻¹ᵁ U) (g.left ⁻¹ᵁ V)
            (transferUnitOn f M le_rfl m) (transferUnitOn g N le_rfl n)) :=
  exists_carries_of_eq (externalProduct_obj_obj_eq M N)
    (externalProduct_obj_obj_eq ((modulePullback f).obj M) ((modulePullback g).obj N))
    (fun U V m n => externalPairing_app_heq U V m n)
    (fun U V _ _ => externalPairing_app_heq (f.left ⁻¹ᵁ U) (g.left ⁻¹ᵁ V) _ _)
    (exists_tensorPairedHom f g hf hg M N)

/-- **`F^* (M ⊠ N) ⟶ f^* M ⊠ g^* N`** for `F` over `f` and `g`. -/
def externalPullbackHom (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (modulePullback F).obj (((externalProduct X Y).obj M).obj N) ⟶
      ((externalProduct X' Y').obj ((modulePullback f).obj M)).obj ((modulePullback g).obj N) :=
  (exists_externalPullbackHom f g hf hg M N).choose

/-- The comparison takes `1 ⊗ (m ⊠ n)` to `(1 ⊗ m) ⊠ (1 ⊗ n)`. -/
theorem carries_externalPullbackHom (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {U : X.left.Opens} (m : DSections M U)
    {V : Y.left.Opens} (n : DSections N V) :
    Carries F (externalPullbackHom f g hf hg M N) ((externalPairing X Y M N).app U V m n)
      ((externalPairing X' Y' _ _).app (f.left ⁻¹ᵁ U) (g.left ⁻¹ᵁ V)
        (transferUnitOn f M le_rfl m) (transferUnitOn g N le_rfl n)) :=
  (exists_externalPullbackHom f g hf hg M N).choose_spec.2 U V m n

theorem isIso_externalPullbackHom (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsIso (externalPullbackHom f g hf hg M N) :=
  (exists_externalPullbackHom f g hf hg M N).choose_spec.1

/-- The comparison followed by maps of the factors. -/
theorem carries_externalPullbackHom_map (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
    (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {ρ : (modulePullback f).obj M ⟶ M'} {σ : (modulePullback g).obj N ⟶ N'}
    {U : X.left.Opens} {m : DSections M U} {U' : X'.left.Opens} {m' : DSections M' U'}
    (hm : Carries f ρ m m') {V : Y.left.Opens} {n : DSections N V} {V' : Y'.left.Opens}
    {n' : DSections N' V'} (hn : Carries g σ n n') :
    Carries F (externalPullbackHom f g hf hg M N ≫
        ((externalProduct X' Y').map ρ).app _ ≫ ((externalProduct X' Y').obj M').map σ)
      ((externalPairing X Y M N).app U V m n) ((externalPairing X' Y' M' N').app U' V' m' n') := by
  obtain ⟨hU, em⟩ := hm
  obtain ⟨hV, en⟩ := hn
  obtain ⟨hle, -⟩ := id (carries_externalPullbackHom f g hf hg M N m n)
  have h := (carries_externalPullbackHom f g hf hg M N m n).postcomp
    (((externalProduct X' Y').map ρ).app _ ≫ ((externalProduct X' Y').obj M').map σ)
  rw [externalProduct_map_externalPairing, em, en, (externalPairing X' Y' M' N').app_restrict] at h
  obtain ⟨h₁, e₁⟩ := h
  have h₂ : (prod.fst : X' ⨯ Y' ⟶ X').left ⁻¹ᵁ (f.left ⁻¹ᵁ U) ⊓ (prod.snd : X' ⨯ Y' ⟶ Y').left ⁻¹ᵁ (g.left ⁻¹ᵁ V) ≤
      (prod.fst : X' ⨯ Y' ⟶ X').left ⁻¹ᵁ U' ⊓ (prod.snd : X' ⨯ Y' ⟶ Y').left ⁻¹ᵁ V' :=
    inf_le_inf ((Opens.map _).map (homOfLE hU)).le ((Opens.map _).map (homOfLE hV)).le
  exact ⟨h₁.trans h₂, e₁.trans (restrictDSection_restrictDSection (M := _) h₂ h₁ _)⟩

end Product

section OfLaws

/-- An external system on smooth spaces from its laws, the comparisons of identities and composites
being given as maps between the modules themselves. The inverse images, products and comparisons
are variables here, so that nothing is unfolded in comparing the two forms of the laws. -/
def ExternalSystem.ofSmoothLaws {Φ : PullbackSystem (V := SmoothSpace k) SmoothSpace.Modules}
    (tensor : SmoothSpace k ⥤ SmoothSpace k ⥤ SmoothSpace k)
    (ext : ∀ P Q : SmoothSpace k, P.Modules ⥤ Q.Modules ⥤ ((tensor.obj P).obj Q).Modules)
    (hl : ∀ {P Q : SmoothSpace k} (A : P.Modules), ((ext P Q).obj A).Additive ∧
      PreservesFiniteLimits ((ext P Q).obj A) ∧ PreservesFiniteColimits ((ext P Q).obj A))
    (hr : ∀ {P Q : SmoothSpace k} (B : Q.Modules), ((ext P Q).flip.obj B).Additive ∧
      PreservesFiniteLimits ((ext P Q).flip.obj B) ∧
        PreservesFiniteColimits ((ext P Q).flip.obj B))
    (theta : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
      (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).obj (((ext U W).obj A).obj B) ⟶
        ((ext P Q).obj ((Φ.pull f).obj A)).obj ((Φ.pull g).obj B))
    (hnl : ∀ (P U Q W : SmoothSpace k) (f : P ⟶ U) (g : Q ⟶ W) (A A' : U.Modules) (a : A ⟶ A')
      (B : W.Modules),
      (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).map (((ext U W).map a).app B) ≫
          theta f g A' B =
        theta f g A B ≫ ((ext P Q).map ((Φ.pull f).map a)).app _)
    (hnr : ∀ (P U Q W : SmoothSpace k) (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B B' : W.Modules)
      (b : B ⟶ B'),
      (Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).map (((ext U W).obj A).map b) ≫
          theta f g A B' =
        theta f g A B ≫ ((ext P Q).obj _).map ((Φ.pull g).map b))
    (hid : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules)
      (e : (Φ.pull ((tensor.map (𝟙 P)).app Q ≫ (tensor.obj P).map (𝟙 Q))).obj
          (((ext P Q).obj A).obj B) =
        (Φ.pull (𝟙 ((tensor.obj P).obj Q))).obj (((ext P Q).obj A).obj B))
      (a : (Φ.pull (𝟙 P)).obj A ⟶ A) (_ : a = (Φ.idMap P).app A)
      (b : (Φ.pull (𝟙 Q)).obj B ⟶ B) (_ : b = (Φ.idMap Q).app B)
      (c : (Φ.pull (𝟙 ((tensor.obj P).obj Q))).obj (((ext P Q).obj A).obj B) ⟶
        ((ext P Q).obj A).obj B) (_ : c = (Φ.idMap _).app _),
      theta (𝟙 P) (𝟙 Q) A B ≫ ((ext P Q).map a).app _ ≫ ((ext P Q).obj A).map b = eqToHom e ≫ c)
    (hcomp : ∀ (P' P U Q' Q W : SmoothSpace k) (f' : P' ⟶ P) (f : P ⟶ U) (g' : Q' ⟶ Q)
      (g : Q ⟶ W) (A : U.Modules) (B : W.Modules)
      (e : ((tensor.map f').app Q' ≫ (tensor.obj P).map g') ≫
          (tensor.map f).app Q ≫ (tensor.obj U).map g =
        (tensor.map (f' ≫ f)).app Q' ≫ (tensor.obj U).map (g' ≫ g))
      (a : (Φ.pull (f' ≫ f)).obj A ⟶ (Φ.pull f').obj ((Φ.pull f).obj A))
      (_ : a = (Φ.compMap f' f _ rfl).app A)
      (b : (Φ.pull (g' ≫ g)).obj B ⟶ (Φ.pull g').obj ((Φ.pull g).obj B))
      (_ : b = (Φ.compMap g' g _ rfl).app B)
      (c : (Φ.pull ((tensor.map (f' ≫ f)).app Q' ≫ (tensor.obj U).map (g' ≫ g))).obj
          (((ext U W).obj A).obj B) ⟶
        (Φ.pull ((tensor.map f').app Q' ≫ (tensor.obj P).map g')).obj
          ((Φ.pull ((tensor.map f).app Q ≫ (tensor.obj U).map g)).obj (((ext U W).obj A).obj B)))
      (_ : c = (Φ.compMap _ _ _ e).app _),
      theta (f' ≫ f) (g' ≫ g) A B ≫
          ((ext P' Q').map a).app _ ≫ ((ext P' Q').obj _).map b =
        c ≫ (Φ.pull _).map (theta f g A B) ≫ theta f' g' _ _) :
    ExternalSystem Φ where
  tensor := tensor
  ext := ext
  additive_obj A := (hl A).1
  preservesFiniteLimits_obj A := (hl A).2.1
  preservesFiniteColimits_obj A := (hl A).2.2
  additive_flip B := (hr B).1
  preservesFiniteLimits_flip B := (hr B).2.1
  preservesFiniteColimits_flip B := (hr B).2.2
  theta := theta
  theta_naturality_left := @fun P U Q W f g A A' a B => hnl P U Q W f g A A' a B
  theta_naturality_right := @fun P U Q W f g A B B' b => hnr P U Q W f g A B B' b
  theta_id P Q A B := hid P Q A B _ _ rfl _ rfl _ rfl
  theta_comp f' f g' g A B e := hcomp _ _ _ _ _ _ f' f g' g A B e _ rfl _ rfl _ rfl

end OfLaws

section System

namespace SmoothSpace

omit [CharZero k] in
/-- A product of two maps followed by the first projection. -/
theorem tensorMap_fst {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≫ f.map =
      Hom.map ((prodBifunctor.map f).app Q ≫ (prodBifunctor.obj U).map g) ≫ prod.fst :=
  ((Category.assoc (prod.map f.map (𝟙 Q.toOver)) (prod.map (𝟙 U.toOver) g.map) _).trans
    ((congrArg (prod.map f.map (𝟙 Q.toOver) ≫ ·)
      ((prod.map_fst _ _).trans (Category.comp_id _))).trans (prod.map_fst _ _))).symm

omit [CharZero k] in
/-- A product of two maps followed by the second projection. -/
theorem tensorMap_snd {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≫ g.map =
      Hom.map ((prodBifunctor.map f).app Q ≫ (prodBifunctor.obj U).map g) ≫ prod.snd :=
  ((Category.assoc (prod.map f.map (𝟙 Q.toOver)) (prod.map (𝟙 U.toOver) g.map) _).trans
    ((congrArg (prod.map f.map (𝟙 Q.toOver) ≫ ·) (prod.map_snd _ _)).trans
      ((prod.map_snd_assoc _ _ _).trans (congrArg _ (Category.id_comp _))))).symm

instance smooth_prod_toOver (P Q : SmoothSpace k) : Smooth (P.toOver ⨯ Q.toOver).hom :=
  (P.prod Q).smooth

end SmoothSpace

variable {P' P U Q' Q W : SmoothSpace k}

/-- The comparison of an identity takes `1 ⊗ m` to `m`. -/
theorem carries_idMap (P : SmoothSpace k) (A : P.Modules) {V : P.toOver.left.Opens}
    (m : DSections A V) :
    Carries (SmoothSpace.Hom.map (𝟙 P)) (((smoothPullbackSystem k).idMap P).app A) m m :=
  ⟨le_rfl, idMap_app_transferUnitOn P A le_rfl m⟩

variable (k) in
/-- The external products on smooth spaces, typed over the products of spaces. -/
abbrev smoothExternalProduct (P Q : SmoothSpace k) :
    P.Modules ⥤ Q.Modules ⥤ ((SmoothSpace.prodBifunctor.obj P).obj Q).Modules :=
  externalProduct P.toOver Q.toOver

/-- The external products on smooth spaces are exact in the second variable. -/
theorem exact_smoothExternalProduct_obj {P Q : SmoothSpace k} (A : P.Modules) :
    ((smoothExternalProduct k P Q).obj A).Additive ∧
      PreservesFiniteLimits ((smoothExternalProduct k P Q).obj A) ∧
        PreservesFiniteColimits ((smoothExternalProduct k P Q).obj A) :=
  ⟨additive_externalProduct_obj A, preservesFiniteLimits_externalProduct_obj A,
    preservesFiniteColimits_externalProduct_obj A⟩

/-- The external product is exact in the first variable, over any scheme equal to the product. -/
private theorem exact_externalProduct_flip {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (h : (X ⨯ Y) = Z)
    (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)) (hF : HEq F (externalProduct X Y))
    (B : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (F.flip.obj B).Additive ∧ PreservesFiniteLimits (F.flip.obj B) ∧
      PreservesFiniteColimits (F.flip.obj B) := by
  subst h
  obtain rfl := eq_of_heq hF
  exact ⟨additive_externalProduct_flip_obj B, preservesFiniteLimits_externalProduct_flip B,
    preservesFiniteColimits_externalProduct_flip B⟩

/-- The same for the modules on smooth spaces. -/
private theorem exact_flip_of_eq {P Q R : SmoothSpace k} (h : (P.toOver ⨯ Q.toOver) = R.toOver)
    (F : P.Modules ⥤ Q.Modules ⥤ R.Modules) (hF : HEq F (externalProduct P.toOver Q.toOver))
    (B : Q.Modules) : (F.flip.obj B).Additive ∧ PreservesFiniteLimits (F.flip.obj B) ∧
      PreservesFiniteColimits (F.flip.obj B) :=
  exact_externalProduct_flip h F hF B

/-- The external products on smooth spaces are exact in the first variable. -/
theorem exact_smoothExternalProduct_flip {P Q : SmoothSpace k} (B : Q.Modules) :
    ((smoothExternalProduct k P Q).flip.obj B).Additive ∧
      PreservesFiniteLimits ((smoothExternalProduct k P Q).flip.obj B) ∧
        PreservesFiniteColimits ((smoothExternalProduct k P Q).flip.obj B) :=
  exact_flip_of_eq rfl (smoothExternalProduct k P Q) HEq.rfl B

/-- Carried sections, typed in the system of inverse images: a map is then never unfolded to
compare two ways of writing its objects. -/
def SmoothCarries (F : P ⟶ U) {E : U.Modules} {E' : P.Modules}
    (α : ((smoothPullbackSystem k).pull F).obj E ⟶ E') {V : U.toOver.left.Opens}
    (s : DSections E V) {V' : P.toOver.left.Opens} (s' : DSections E' V') : Prop :=
  Carries F.map α s s'

/-- A carried section followed by a map. -/
theorem SmoothCarries.postcomp {F : P ⟶ U} {E : U.Modules} {E' : P.Modules}
    {α : ((smoothPullbackSystem k).pull F).obj E ⟶ E'} {V : U.toOver.left.Opens}
    {s : DSections E V} {V' : P.toOver.left.Opens} {s' : DSections E' V'}
    (h : SmoothCarries F α s s') {E'' : P.Modules} (β : E' ⟶ E'') :
    SmoothCarries F (α ≫ β) s (β.val.app (op V') s') :=
  Carries.postcomp h β

/-- A map before a carried section. -/
theorem SmoothCarries.map_comp {F : P ⟶ U} {E₀ E : U.Modules} (a : E₀ ⟶ E) {E' : P.Modules}
    {α : ((smoothPullbackSystem k).pull F).obj E ⟶ E'} {V : U.toOver.left.Opens}
    {s : DSections E₀ V} {t : DSections E V} (e : a.val.app (op V) s = t)
    {V' : P.toOver.left.Opens} {s' : DSections E' V'} (h : SmoothCarries F α t s') :
    SmoothCarries F (((smoothPullbackSystem k).pull F).map a ≫ α) s s' := by
  subst e
  exact Carries.map_comp a h

/-- A map after a carried section, with its value. -/
theorem SmoothCarries.postcomp_eq {F : P ⟶ U} {E : U.Modules} {E' : P.Modules}
    {α : ((smoothPullbackSystem k).pull F).obj E ⟶ E'} {V : U.toOver.left.Opens}
    {s : DSections E V} {V' : P.toOver.left.Opens} {s' : DSections E' V'}
    (h : SmoothCarries F α s s') {E'' : P.Modules} (β : E' ⟶ E'') {t : DSections E'' V'}
    (e : β.val.app (op V') s' = t) : SmoothCarries F (α ≫ β) s t :=
  e ▸ h.postcomp β

/-- Carried sections compose. -/
theorem SmoothCarries.comp {R S T : SmoothSpace k} {r : R ⟶ S} {s : S ⟶ T} {h : R ⟶ T}
    {e : r ≫ s = h} {G : T.Modules}
    {c : ((smoothPullbackSystem k).pull h).obj G ⟶
      ((smoothPullbackSystem k).pull r).obj (((smoothPullbackSystem k).pull s).obj G)}
    (hc : c = ((smoothPullbackSystem k).compMap r s h e).app G) {E : S.Modules} {E' : R.Modules}
    {β : ((smoothPullbackSystem k).pull s).obj G ⟶ E}
    {α : ((smoothPullbackSystem k).pull r).obj E ⟶ E'}
    {O : T.toOver.left.Opens} {t : DSections G O} {V : S.toOver.left.Opens} {m : DSections E V}
    {V' : R.toOver.left.Opens} {m' : DSections E' V'}
    (hβ : SmoothCarries s β t m) (hα : SmoothCarries r α m m') :
    SmoothCarries h (c ≫ ((smoothPullbackSystem k).pull r).map β ≫ α) t m' := by
  subst hc
  exact Carries.comp (isPullbackComposition_compMap k r s e G) hβ hα

/-- The comparison of an identity takes `1 ⊗ m` to `m`. -/
theorem smoothCarries_idMap {R : SmoothSpace k} {M : R.Modules}
    {c : ((smoothPullbackSystem k).pull (𝟙 R)).obj M ⟶ M}
    (hc : c = ((smoothPullbackSystem k).idMap R).app M) {V : R.toOver.left.Opens}
    (m : DSections M V) : SmoothCarries (𝟙 R) c m m := by
  subst hc
  exact ⟨le_rfl, idMap_app_transferUnitOn R M le_rfl m⟩

/-- The comparison of an identity after an equality of maps takes `1 ⊗ m` to `m`. -/
theorem smoothCarries_eqToHom_idMap {R : SmoothSpace k} {F : R ⟶ R} (hF : F = 𝟙 R) {M : R.Modules}
    (e : ((smoothPullbackSystem k).pull F).obj M = ((smoothPullbackSystem k).pull (𝟙 R)).obj M)
    {c : ((smoothPullbackSystem k).pull (𝟙 R)).obj M ⟶ M}
    (hc : c = ((smoothPullbackSystem k).idMap R).app M)
    {V : R.toOver.left.Opens} (m : DSections M V) : SmoothCarries F (eqToHom e ≫ c) m m := by
  subst hF
  rw [eqToHom_refl, Category.id_comp]
  exact smoothCarries_idMap hc m

/-- The comparison of a composite carries `m` to `1 ⊗ (1 ⊗ m)`. -/
theorem smoothCarries_compMap {R S T : SmoothSpace k} {r : R ⟶ S} {s : S ⟶ T} {A : T.Modules}
    {c : ((smoothPullbackSystem k).pull (r ≫ s)).obj A ⟶
      ((smoothPullbackSystem k).pull r).obj (((smoothPullbackSystem k).pull s).obj A)}
    (hc : c = ((smoothPullbackSystem k).compMap r s _ rfl).app A)
    {V : T.toOver.left.Opens} (m : DSections A V) :
    SmoothCarries (r ≫ s) c m
      (transferUnitOn r.map (((smoothPullbackSystem k).pull s).obj A) le_rfl
        (transferUnitOn s.map A le_rfl m)) := by
  subst hc
  exact ⟨le_rfl, (isPullbackComposition_compMap k r s rfl A _ _ m le_rfl le_rfl).trans
    (restrictDSection_self _ _ _).symm⟩

/-- The comparison over a product of smooth maps. -/
def smoothTheta (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules) :
    ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map f).app Q ≫
        (SmoothSpace.prodBifunctor.obj U).map g)).obj
          (((smoothExternalProduct k U W).obj A).obj B) ⟶
      ((smoothExternalProduct k P Q).obj (((smoothPullbackSystem k).pull f).obj A)).obj
        (((smoothPullbackSystem k).pull g).obj B) :=
  externalPullbackHom f.map g.map (SmoothSpace.tensorMap_fst f g) (SmoothSpace.tensorMap_snd f g)
    A B

/-- The comparison takes `1 ⊗ (m ⊠ n)` to `(1 ⊗ m) ⊠ (1 ⊗ n)`. -/
theorem smoothCarries_theta (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules)
    {V : U.toOver.left.Opens} (m : DSections A V) {V' : W.toOver.left.Opens}
    (n : DSections B V') :
    SmoothCarries ((SmoothSpace.prodBifunctor.map f).app Q ≫
        (SmoothSpace.prodBifunctor.obj U).map g) (smoothTheta f g A B)
      ((externalPairing U.toOver W.toOver A B).app V V' m n)
      ((externalPairing P.toOver Q.toOver _ _).app (f.map.left ⁻¹ᵁ V) (g.map.left ⁻¹ᵁ V')
        (transferUnitOn f.map A le_rfl m) (transferUnitOn g.map B le_rfl n)) :=
  carries_externalPullbackHom f.map g.map (SmoothSpace.tensorMap_fst f g)
    (SmoothSpace.tensorMap_snd f g) A B m n

/-- Maps out of the inverse image of an external product agree if they carry every product alike. -/
theorem smoothPullback_hom_ext {R : SmoothSpace k} {M : P.Modules} {N : Q.Modules}
    {F : R ⟶ (SmoothSpace.prodBifunctor.obj P).obj Q} {E : R.Modules}
    {α β : ((smoothPullbackSystem k).pull F).obj (((smoothExternalProduct k P Q).obj M).obj N) ⟶ E}
    (h : ∀ (O : P.toOver.left.Opens) (O' : Q.toOver.left.Opens) (m : DSections M O)
      (n : DSections N O'), ∃ (V' : R.toOver.left.Opens) (s : DSections E V'),
        SmoothCarries F α ((externalPairing P.toOver Q.toOver M N).app O O' m n) s ∧
          SmoothCarries F β ((externalPairing P.toOver Q.toOver M N).app O O' m n) s) : α = β :=
  externalPullback_hom_ext h

/-- A map of the first factor on products of sections. -/
theorem smoothMap_pairing_left {A A' : P.Modules} (a : A ⟶ A') (B : Q.Modules)
    (O : P.toOver.left.Opens) (O' : Q.toOver.left.Opens) (m : DSections A O) (n : DSections B O') :
    (((smoothExternalProduct k P Q).map a).app B).val.app _
        ((externalPairing P.toOver Q.toOver A B).app O O' m n) =
      (externalPairing P.toOver Q.toOver A' B).app O O' (a.val.app (op O) m) n := by
  have h : (((smoothExternalProduct k P Q).map a).app B ≫
      ((smoothExternalProduct k P Q).obj A').map (𝟙 B)).val.app _
        ((externalPairing P.toOver Q.toOver A B).app O O' m n) =
      (externalPairing P.toOver Q.toOver A' B).app O O' (a.val.app (op O) m) n :=
    externalProduct_map_externalPairing a (𝟙 B) O O' m n
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h

/-- A map of the second factor on products of sections. -/
theorem smoothMap_pairing_right (A : P.Modules) {B B' : Q.Modules} (b : B ⟶ B')
    (O : P.toOver.left.Opens) (O' : Q.toOver.left.Opens) (m : DSections A O) (n : DSections B O') :
    (((smoothExternalProduct k P Q).obj A).map b).val.app _
        ((externalPairing P.toOver Q.toOver A B).app O O' m n) =
      (externalPairing P.toOver Q.toOver A B').app O O' m (b.val.app (op O') n) := by
  have h : (((smoothExternalProduct k P Q).map (𝟙 A)).app B ≫
      ((smoothExternalProduct k P Q).obj A).map b).val.app _
        ((externalPairing P.toOver Q.toOver A B).app O O' m n) =
      (externalPairing P.toOver Q.toOver A B').app O O' m (b.val.app (op O') n) :=
    externalProduct_map_externalPairing (𝟙 A) b O O' m n
  rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h

/-- The comparison followed by maps of the factors. -/
theorem smoothCarries_theta_map (f : P ⟶ U) (g : Q ⟶ W) {A : U.Modules} {B : W.Modules}
    {A' : P.Modules} {B' : Q.Modules} {ρ : ((smoothPullbackSystem k).pull f).obj A ⟶ A'}
    {σ : ((smoothPullbackSystem k).pull g).obj B ⟶ B'}
    {O : U.toOver.left.Opens} {m : DSections A O} {O₁ : P.toOver.left.Opens}
    {m' : DSections A' O₁} (hm : SmoothCarries f ρ m m') {O' : W.toOver.left.Opens}
    {n : DSections B O'} {O₂ : Q.toOver.left.Opens} {n' : DSections B' O₂}
    (hn : SmoothCarries g σ n n') :
    SmoothCarries ((SmoothSpace.prodBifunctor.map f).app Q ≫
        (SmoothSpace.prodBifunctor.obj U).map g)
      (smoothTheta f g A B ≫ ((smoothExternalProduct k P Q).map ρ).app _ ≫
        ((smoothExternalProduct k P Q).obj A').map σ)
      ((externalPairing U.toOver W.toOver A B).app O O' m n)
      ((externalPairing P.toOver Q.toOver A' B').app O₁ O₂ m' n') := by
  obtain ⟨hU, em⟩ := hm
  obtain ⟨hV, en⟩ := hn
  obtain ⟨h₁, e₁⟩ := (smoothCarries_theta f g A B m n).postcomp
    (((smoothExternalProduct k P Q).map ρ).app _ ≫ ((smoothExternalProduct k P Q).obj A').map σ)
  have h₂ : (prod.fst : P.toOver ⨯ Q.toOver ⟶ _).left ⁻¹ᵁ (f.map.left ⁻¹ᵁ O) ⊓
        (prod.snd : P.toOver ⨯ Q.toOver ⟶ _).left ⁻¹ᵁ (g.map.left ⁻¹ᵁ O') ≤
      (prod.fst : P.toOver ⨯ Q.toOver ⟶ _).left ⁻¹ᵁ O₁ ⊓
        (prod.snd : P.toOver ⨯ Q.toOver ⟶ _).left ⁻¹ᵁ O₂ :=
    inf_le_inf ((Opens.map _).map (homOfLE hU)).le ((Opens.map _).map (homOfLE hV)).le
  refine ⟨h₁.trans h₂, e₁.trans ?_⟩
  refine (congrArg (restrictDSection _ h₁) ((externalProduct_map_externalPairing ρ σ _ _ _ _).trans
    ((congrArg₂ (fun p q => (externalPairing P.toOver Q.toOver A' B').app _ _ p q) em en).trans
      ((externalPairing P.toOver Q.toOver A' B').app_restrict hU hV m' n')))).trans ?_
  exact restrictDSection_restrictDSection (M := _) h₂ h₁ _

/-- The comparison is natural in the first factor. -/
theorem smoothTheta_left (f : P ⟶ U) (g : Q ⟶ W) (A A' : U.Modules) (a : A ⟶ A') (B : W.Modules) :
    ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map f).app Q ≫
          (SmoothSpace.prodBifunctor.obj U).map g)).map (((smoothExternalProduct k U W).map a).app B) ≫
        smoothTheta f g A' B =
      smoothTheta f g A B ≫
        ((smoothExternalProduct k P Q).map (((smoothPullbackSystem k).pull f).map a)).app _ :=
  smoothPullback_hom_ext fun O O' m n =>
    ⟨_, _, SmoothCarries.map_comp _ (smoothMap_pairing_left a B O O' m n)
        (smoothCarries_theta f g A' B _ n),
      (smoothCarries_theta f g A B m n).postcomp_eq _ ((smoothMap_pairing_left _ _ _ _ _ _).trans
        (congrArg (fun z => (externalPairing P.toOver Q.toOver _ _).app _ _ z _)
          (map_transferUnitOn f.map a le_rfl m)))⟩

/-- The comparison is natural in the second factor. -/
theorem smoothTheta_right (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B B' : W.Modules) (b : B ⟶ B') :
    ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map f).app Q ≫
          (SmoothSpace.prodBifunctor.obj U).map g)).map (((smoothExternalProduct k U W).obj A).map b) ≫
        smoothTheta f g A B' =
      smoothTheta f g A B ≫ ((smoothExternalProduct k P Q).obj _).map
        (((smoothPullbackSystem k).pull g).map b) :=
  smoothPullback_hom_ext fun O O' m n =>
    ⟨_, _, SmoothCarries.map_comp _ (smoothMap_pairing_right A b O O' m n)
        (smoothCarries_theta f g A B' m _),
      (smoothCarries_theta f g A B m n).postcomp_eq _ ((smoothMap_pairing_right _ _ _ _ _ _).trans
        (congrArg (fun z => (externalPairing P.toOver Q.toOver _ _).app _ _ _ z)
          (map_transferUnitOn g.map b le_rfl n)))⟩

/-- The comparisons of identities. -/
theorem smoothTheta_id (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules)
    (e : ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map (𝟙 P)).app Q ≫
        (SmoothSpace.prodBifunctor.obj P).map (𝟙 Q))).obj (((smoothExternalProduct k P Q).obj A).obj B) =
      ((smoothPullbackSystem k).pull (𝟙 ((SmoothSpace.prodBifunctor.obj P).obj Q))).obj
        (((smoothExternalProduct k P Q).obj A).obj B))
    (a : ((smoothPullbackSystem k).pull (𝟙 P)).obj A ⟶ A)
    (ha : a = ((smoothPullbackSystem k).idMap P).app A)
    (b : ((smoothPullbackSystem k).pull (𝟙 Q)).obj B ⟶ B)
    (hb : b = ((smoothPullbackSystem k).idMap Q).app B)
    (c : ((smoothPullbackSystem k).pull (𝟙 ((SmoothSpace.prodBifunctor.obj P).obj Q))).obj
        (((smoothExternalProduct k P Q).obj A).obj B) ⟶ ((smoothExternalProduct k P Q).obj A).obj B)
    (hc : c = ((smoothPullbackSystem k).idMap _).app _) :
    smoothTheta (𝟙 P) (𝟙 Q) A B ≫ ((smoothExternalProduct k P Q).map a).app _ ≫
        ((smoothExternalProduct k P Q).obj A).map b = eqToHom e ≫ c :=
  smoothPullback_hom_ext fun _ _ m n =>
    ⟨_, _, smoothCarries_theta_map _ _ (smoothCarries_idMap ha m) (smoothCarries_idMap hb n),
      smoothCarries_eqToHom_idMap (by simp) e hc _⟩

/-- The comparisons of composites. -/
theorem smoothTheta_comp (f' : P' ⟶ P) (f : P ⟶ U) (g' : Q' ⟶ Q) (g : Q ⟶ W) (A : U.Modules)
    (B : W.Modules)
    (e : ((SmoothSpace.prodBifunctor.map f').app Q' ≫ (SmoothSpace.prodBifunctor.obj P).map g') ≫
        (SmoothSpace.prodBifunctor.map f).app Q ≫ (SmoothSpace.prodBifunctor.obj U).map g =
      (SmoothSpace.prodBifunctor.map (f' ≫ f)).app Q' ≫
        (SmoothSpace.prodBifunctor.obj U).map (g' ≫ g))
    (a : ((smoothPullbackSystem k).pull (f' ≫ f)).obj A ⟶
      ((smoothPullbackSystem k).pull f').obj (((smoothPullbackSystem k).pull f).obj A))
    (ha : a = ((smoothPullbackSystem k).compMap f' f _ rfl).app A)
    (b : ((smoothPullbackSystem k).pull (g' ≫ g)).obj B ⟶
      ((smoothPullbackSystem k).pull g').obj (((smoothPullbackSystem k).pull g).obj B))
    (hb : b = ((smoothPullbackSystem k).compMap g' g _ rfl).app B)
    (c : ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map (f' ≫ f)).app Q' ≫
        (SmoothSpace.prodBifunctor.obj U).map (g' ≫ g))).obj
          (((smoothExternalProduct k U W).obj A).obj B) ⟶
      ((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map f').app Q' ≫
          (SmoothSpace.prodBifunctor.obj P).map g')).obj
        (((smoothPullbackSystem k).pull ((SmoothSpace.prodBifunctor.map f).app Q ≫
          (SmoothSpace.prodBifunctor.obj U).map g)).obj (((smoothExternalProduct k U W).obj A).obj B)))
    (hc : c = ((smoothPullbackSystem k).compMap _ _ _ e).app _) :
    smoothTheta (f' ≫ f) (g' ≫ g) A B ≫ ((smoothExternalProduct k P' Q').map a).app _ ≫
        ((smoothExternalProduct k P' Q').obj _).map b =
      c ≫ ((smoothPullbackSystem k).pull _).map (smoothTheta f g A B) ≫ smoothTheta f' g' _ _ :=
  smoothPullback_hom_ext fun _ _ m n =>
    ⟨_, _, smoothCarries_theta_map _ _ (smoothCarries_compMap ha m) (smoothCarries_compMap hb n),
      SmoothCarries.comp hc (smoothCarries_theta f g A B m n)
        (smoothCarries_theta f' g' _ _ _ _)⟩

variable (k) in
/-- **External products of D-modules along smooth maps.** -/
def smoothExternalSystem : ExternalSystem (smoothPullbackSystem k) :=
  ExternalSystem.ofSmoothLaws SmoothSpace.prodBifunctor (smoothExternalProduct k)
    exact_smoothExternalProduct_obj exact_smoothExternalProduct_flip (@smoothTheta k _ _)
    (fun _ _ _ _ => smoothTheta_left) (fun _ _ _ _ => smoothTheta_right)
    smoothTheta_id (fun _ _ _ _ _ _ => smoothTheta_comp)

/-- The comparison of the system is fixed on the sections `m ⊠ n`. -/
theorem carries_theta (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules)
    {V : U.toOver.left.Opens} (m : DSections A V) {V' : W.toOver.left.Opens}
    (n : DSections B V') :
    Carries (SmoothSpace.Hom.map
        ((SmoothSpace.prodBifunctor.map f).app Q ≫ (SmoothSpace.prodBifunctor.obj U).map g))
      ((smoothExternalSystem k).theta f g A B)
      ((externalPairing U.toOver W.toOver A B).app V V' m n)
      ((externalPairing P.toOver Q.toOver _ _).app (f.map.left ⁻¹ᵁ V) (g.map.left ⁻¹ᵁ V')
        (transferUnitOn f.map A le_rfl m) (transferUnitOn g.map B le_rfl n)) :=
  smoothCarries_theta f g A B m n

/-- The comparison of the system as a comparison of pairings. -/
theorem isPairingPullback_theta (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules) :
    IsPairingPullback (SmoothSpace.Hom.map
        ((SmoothSpace.prodBifunctor.map f).app Q ≫ (SmoothSpace.prodBifunctor.obj U).map g))
      (externalPairing U.toOver W.toOver A B) (externalPairing P.toOver Q.toOver _ _)
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      ((smoothExternalSystem k).theta f g A B) :=
  fun _ _ _ m n hW hW' => (carries_theta f g A B m n).app hW hW'

/-- The comparison of the system is invertible. -/
theorem isIso_theta (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules) :
    IsIso ((smoothExternalSystem k).theta f g A B) :=
  isIso_externalPullbackHom f.map g.map (SmoothSpace.tensorMap_fst f g)
    (SmoothSpace.tensorMap_snd f g) A B

end System

end LanglandsSatake

end
