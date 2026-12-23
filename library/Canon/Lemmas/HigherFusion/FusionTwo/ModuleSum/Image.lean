import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Splittings and equivalences of module 2-categories

* `HigherFusion.isSplitting_image`: an equivalence of module 2-categories carries a splitting to a
  splitting.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)]

section Image

variable [IsLocallyAdditive M] {F : M ⥤ᵖ N}

/-- A local equivalence is additive on 2-morphisms. -/
theorem additive_mapFunctor (hF : F.IsBiequivalence) (a b : M) : (F.mapFunctor a b).Additive := by
  have := hF.2 a b
  have : HasBinaryBiproducts (a ⟶ b) := hasBinaryBiproducts_of_finite_biproducts _
  have : HasBinaryProducts (a ⟶ b) := inferInstance
  exact Functor.additive_of_preserves_binary_products _

/-- The image of a direct sum under a local equivalence. -/
theorem exists_directSum_image (hF : F.IsBiequivalence) {p q : M} (S : BinaryDirectSum p q) :
    ∃ S' : BinaryDirectSum (F.obj p) (F.obj q), S'.pt = F.obj S.pt := by
  have (a b : M) := additive_mapFunctor hF a b
  have hz {a b : M} {f : a ⟶ b} (hf : IsZero f) : IsZero (F.map f) :=
    (F.mapFunctor a b).map_isZero hf
  let c := (F.mapFunctor S.pt S.pt).mapBinaryBicone S.bicone
  exact ⟨{
    pt := F.obj S.pt
    ι₁ := F.map S.ι₁
    ι₂ := F.map S.ι₂
    π₁ := F.map S.π₁
    π₂ := F.map S.π₂
    ιπ₁ := (F.mapComp _ _).symm ≪≫ F.map₂Iso S.ιπ₁ ≪≫ F.mapId _
    ιπ₂ := (F.mapComp _ _).symm ≪≫ F.map₂Iso S.ιπ₂ ≪≫ F.mapId _
    isZero_ι₁_π₂ := (hz S.isZero_ι₁_π₂).of_iso (F.mapComp _ _).symm
    isZero_ι₂_π₁ := (hz S.isZero_ι₂_π₁).of_iso (F.mapComp _ _).symm
    bicone := binaryBiconeOfIso c (F.mapComp _ _) (F.mapComp _ _)
    isBilimit := binaryBiconeOfIsoIsBilimit (mapBinaryBiconeIsBilimit _ S.isBilimit) _ _
    biconeIso := F.map₂Iso S.biconeIso ≪≫ F.mapId _ }, rfl⟩

end Image

/-- The objects equivalent to the image of an object of a family. -/
def imageFamily (F : M ⥤ᵖ N) (P : M → Prop) (n : N) : Prop :=
  ∃ m, P m ∧ Nonempty (F.obj m ≌ n)

section Zero

variable [IsLocallyAdditive M] [IsLocallyAdditive N] {F : M ⥤ᵖ N}

/-- A 1-morphism is zero if it is zero between equivalent objects. -/
theorem isZero_of_conj {x x' y y' : N} (e : x ≌ x') (e' : y ≌ y') {f : x' ⟶ y'}
    (h : IsZero (e.hom ≫ f ≫ e'.inv)) : IsZero f :=
  (isZero_comp_right_of_add (@IsLocallyAdditive.whiskerLeft_add N _ _ _) e.inv
    (isZero_comp_left_of_add (@IsLocallyAdditive.add_whiskerRight N _ _ _) h e'.hom)).of_iso
    ((λ_ f).symm ≪≫ whiskerRightIso e.counit.symm f ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e.inv
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ e'.counit.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _) e'.hom))

omit [IsLocallyAdditive N] in
/-- A local equivalence reflects zero objects. -/
theorem isZero_id_of_obj (hF : F.IsBiequivalence) {m : M} (h : IsZero (𝟙 (F.obj m))) :
    IsZero (𝟙 m) := by
  have := additive_mapFunctor hF m m
  have := hF.2 m m
  refine (IsZero.iff_id_eq_zero _).2 ((F.mapFunctor m m).map_injective ?_)
  exact (h.of_iso (F.mapId m)).eq_of_src _ _

/-- Between the images of two families there are only zero 1-morphisms if there are only such
between the families. -/
theorem isZero_image (hF : F.IsBiequivalence) {P Q : M → Prop}
    (h : ∀ {x y : M} (f : x ⟶ y), P x → Q y → IsZero f) {n n' : N} (f : n ⟶ n')
    (hn : imageFamily F P n) (hn' : imageFamily F Q n') : IsZero f := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hn
  obtain ⟨m', hm', ⟨e'⟩⟩ := hn'
  have := hF.2 m m'
  have := additive_mapFunctor hF m m'
  exact isZero_of_conj e e' (((F.mapFunctor m m').map_isZero (h _ hm hm')).of_iso
    ((F.mapFunctor m m').objObjPreimageIso _).symm)

end Zero

section Module

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

omit [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)] in
/-- The image of an invariant family is invariant. -/
theorem image_actObj (F : ModuleTwoFunctor A B) {P : M → Prop}
    (hP : ∀ c {m}, P m → P (A.actObj c m)) (c : C) {n : N}
    (hn : imageFamily F.toPseudofunctor P n) :
    imageFamily F.toPseudofunctor P (B.actObj c n) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hn
  obtain ⟨x, -⟩ := F.χ_isEquivalence (c, m)
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
    (⟨x.hom, ⟨x.counit.symm⟩, ⟨x.unit.symm⟩⟩ : Bicategory.IsEquivalence x.inv)
    (IsEquivalence.map' B.act (f := (𝟙 c ×ₘ e.hom : (c, F.obj m) ⟶ (c, n)))
      ⟨𝟙 c ×ₘ e.inv, ⟨Iso.prod (λ_ (𝟙 c)).symm e.unit⟩, ⟨Iso.prod (λ_ (𝟙 c)) e.counit⟩⟩)
  exact ⟨A.actObj c m, hP c hm, ⟨.mkOfAdjointifyCounit η ε⟩⟩

variable [IsLocallyAdditive M] [IsLocallyAdditive N]

/-- An equivalence of module 2-categories carries a splitting to a splitting. -/
theorem isSplitting_image (F : ModuleTwoFunctor A B) (hF : F.toPseudofunctor.IsBiequivalence)
    {P Q : M → Prop} (h : A.IsSplitting P Q) :
    B.IsSplitting (imageFamily F.toPseudofunctor P) (imageFamily F.toPseudofunctor Q) where
  act_left := image_actObj F h.act_left
  act_right := image_actObj F h.act_right
  isZero_of_left := isZero_image hF h.isZero_of_left
  isZero_of_right := isZero_image hF h.isZero_of_right
  exists_directSum n := by
    obtain ⟨m, ⟨e⟩⟩ := hF.1 n
    obtain ⟨p, q, S, hp, hq, ⟨e'⟩⟩ := h.exists_directSum m
    obtain ⟨S', hS'⟩ := exists_directSum_image hF S
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
      (IsEquivalence.map' F.toPseudofunctor (f := e'.hom) ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩)
      (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
    exact ⟨_, _, S', ⟨p, hp, ⟨.id _⟩⟩, ⟨q, hq, ⟨.id _⟩⟩, ⟨by
      rw [hS']
      exact .mkOfAdjointifyCounit η ε⟩⟩

/-- A module 2-category that is equivalent to an indecomposable one is indecomposable. -/
theorem isIndecomposable_of_equivalence (F : ModuleTwoFunctor A B)
    (hF : F.toPseudofunctor.IsBiequivalence) (hB : B.IsIndecomposable) : A.IsIndecomposable := by
  refine ⟨?_, fun P Q h => ?_⟩
  · obtain ⟨n, hn⟩ := hB.1
    obtain ⟨m, ⟨e⟩⟩ := hF.1 n
    refine ⟨m, fun hm => hn ?_⟩
    have := additive_mapFunctor hF m m
    have h₀ : IsZero (𝟙 (F.obj m)) :=
      ((F.toPseudofunctor.mapFunctor m m).map_isZero hm).of_iso (F.toPseudofunctor.mapId m).symm
    exact isZero_of_conj e e (isZero_of_isZero_id_source _ h₀)
  · exact (hB.2 _ _ (isSplitting_image F hF h)).imp
      (fun h' m hm => isZero_id_of_obj hF (h' _ ⟨m, hm, ⟨.id _⟩⟩))
      fun h' m hm => isZero_id_of_obj hF (h' _ ⟨m, hm, ⟨.id _⟩⟩)

end Module

end HigherFusion
