/-
Cocentre modules are transported along equivalences.
-/
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.KongZheng.TransportAction
import Canon.Lemmas.TensorCat.MoritaRestrict

/-!
# Equivalences and cocentre modules

An action is carried along equivalences of the category that acts and of the one that is acted on.
So whether some action of `B` on `A` makes `A` a cocentre module, `HigherFusion.IsCocentreModule`,
depends on `B` only up to braided equivalence and on `A` only up to linear equivalence.

* `FurtherNotions.isCocentreModule_of_equivalence`: a category linearly equivalent to a cocentre module
  is one, with the transported action.
* `FurtherNotions.exists_isCocentreModule_of_isBraidedEquivalent`: a cocentre module over a braided
  category is one over every category braided equivalent to it, with some action.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  HigherFusion
open Functor.OplaxMonoidal (δ η comp_δ comp_η)

noncomputable section

namespace FurtherNotions

/-- The transported action makes a module category. -/
theorem isModuleCategory_transportAction {k : Type*} [Field k] {B : Type*} [Category* B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] {A A' : Type*} [Category* A]
    [Preadditive A] [Linear k A] [Category* A'] [Preadditive A'] [Linear k A']
    [MonoidalLeftAction B A'] [IsModuleCategory k B A'] (e : A ≌ A') [e.functor.Additive]
    [e.functor.Linear k] :
    letI := transportAction e.functor (A := B)
    IsModuleCategory k B A := by
  let := transportAction e.functor (A := B)
  have ha : e.symm.functor.Additive := e.inverse_additive
  have hl : e.symm.functor.Linear k := e.inverseLinear k
  have h : IsLocallyFinite k A := IsLocallyFinite.of_equivalence k e.symm
  have hA := actionLinear_transportAction (k := k) (A := B) e.functor
  have i (a : A) : actionRight B a ≅ actionRight B (e.functor.obj a) ⋙ e.inverse :=
    NatIso.ofComponents (fun b => e.unitIso.app _ ≪≫
      e.inverse.mapIso (transportIso e.functor b a)) fun {b b'} f => by
      have h₁ : transportHom e.functor (f ⊵ₗ e.functor.obj a) ≫ e.unit.app (transportObj _ b' a) =
          e.unit.app (transportObj _ b a) ≫
            e.inverse.map (e.functor.map (transportHom e.functor (f ⊵ₗ e.functor.obj a))) :=
        e.unit.naturality _
      change transportHom e.functor (f ⊵ₗ e.functor.obj a) ≫ e.unit.app (transportObj _ b' a) ≫
        e.inverse.map (transportIso e.functor b' a).hom = (e.unit.app (transportObj _ b a) ≫
          e.inverse.map (transportIso e.functor b a).hom) ≫ e.inverse.map (f ⊵ₗ e.functor.obj a)
      rw [reassoc_of% h₁, map_transportHom]
      simp [← Functor.map_comp]
  exact
    { h, hA with
      preservesFiniteLimits_actionRight := fun a =>
        have := IsModuleCategory.preservesFiniteLimits_actionRight (k := k) (C := B)
          (e.functor.obj a)
        have := comp_preservesFiniteLimits (actionRight B (e.functor.obj a)) e.inverse
        preservesFiniteLimits_of_natIso (i a).symm
      preservesFiniteColimits_actionRight := fun a =>
        have := IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := B)
          (e.functor.obj a)
        have := comp_preservesFiniteColimits (actionRight B (e.functor.obj a)) e.inverse
        preservesFiniteColimits_of_natIso (i a).symm }

/-- A category with a linear equivalence to a cocentre module is a cocentre module, with the
transported action. -/
theorem isCocentreModule_of_equivalence {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {A A' : Type 1} [Category.{0} A] [Preadditive A]
    [Linear ℂ A] [Category.{0} A'] [Preadditive A'] [Linear ℂ A'] {m : MonoidalLeftAction B A'}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (e : A ≌ A') [e.functor.Additive] [e.functor.Linear ℂ]
    (h : IsCocentreModule B A' Φ m) : IsCocentreModule B A Φ (transportAction e.functor) := by
  obtain ⟨r, e', G, hG, ι, ⟨h₁, h₂⟩, hT, hE, hM, hnat, hbr, hass, hun⟩ := h
  let act' : MonoidalLeftAction B A := transportAction e.functor
  have hM' := isModuleCategory_transportAction (k := ℂ) (B := B) e
  let K := e'.functor ⋙ DrinfeldCocenter.forget Φ.carrier
  let t (b : B) (a : A) := (transportIso e.functor b a).hom
  refine ⟨r, e.trans e', G, hG, fun b a => K.mapIso (transportIso e.functor b a) ≪≫
    ι b (e.functor.obj a), ⟨inferInstanceAs (e.functor ⋙ K).Additive,
      inferInstanceAs ((e.functor ⋙ K).Linear ℂ)⟩, hT, hE, hM', fun {b b' a a'} f g => ?_,
    fun b a X => ?_, fun b b' a => ?_, fun a => ?_⟩
  · have h : K.map (f ⊙ₗₘ e.functor.map g) ≫ _ = _ := hnat f (e.functor.map g)
    change K.map (e.functor.map (transportHom e.functor (f ⊙ₗₘ e.functor.map g))) ≫
      K.map (t b' a') ≫ (ι b' (e.functor.obj a')).hom =
      (K.map (t b a) ≫ (ι b (e.functor.obj a)).hom) ≫ _
    rw [map_transportHom, ← Functor.map_comp_assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Functor.map_comp, Category.assoc, h]
    exact (Category.assoc _ _ _).symm
  · have h := hbr b (e.functor.obj a) X
    have h' := (e'.functor.map (t b a)).2 X
    change _ ≫ _ ◁ (K.map (t b a) ≫ (ι b (e.functor.obj a)).hom) =
      (K.map (t b a) ≫ (ι b (e.functor.obj a)).hom) ▷ X ≫ _
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h'.symm).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm
  · have h := hass b b' (e.functor.obj a)
    change K.map (e.functor.map (transportAssoc e.functor b b' a).hom) ≫
      (K.map (t b (transportObj e.functor b' a)) ≫ (ι b _).hom) ≫
        _ ◁ (K.map (t b' a) ≫ (ι b' (e.functor.obj a)).hom) =
      (K.map (t (b ⊗ b') a) ≫ (ι (b ⊗ b') (e.functor.obj a)).hom) ≫ _
    have h' : K.map (b ⊴ₗ t b' a) ≫ (ι b (b' ⊙ₗ e.functor.obj a)).hom =
        (ι b (e.functor.obj (transportObj e.functor b' a))).hom ≫ _ ◁ K.map (t b' a) := by
      have h' := hnat (𝟙 b) (t b' a)
      rw [id_actionHom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        id_tensorHom] at h'
      exact h'
    have h'' : K.map (b ⊴ₗ (transportIso e.functor b' a).inv) ≫
        (ι b (e.functor.obj (transportObj e.functor b' a))).hom ≫ _ ◁ K.map (t b' a) =
          (ι b (b' ⊙ₗ e.functor.obj a)).hom := by
      rw [← h', ← Functor.map_comp_assoc, ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [map_transportAssoc_hom, MonoidalCategory.whiskerLeft_comp]
    simp only [Functor.map_comp, Category.assoc]
    rw [← K.map_comp_assoc (transportIso e.functor b (transportObj e.functor b' a)).inv,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h'']
    exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm
  · have h := hun (e.functor.obj a)
    change K.map (e.functor.map (transportUnit e.functor a).hom) =
      (K.map (t (𝟙_ B) a) ≫ (ι (𝟙_ B) (e.functor.obj a)).hom) ≫ _
    rw [map_transportUnit_hom, Functor.map_comp]
    exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- A cocentre module over a braided category is, with some action, a cocentre module over every
category that is braided equivalent to it. -/
theorem exists_isCocentreModule_of_isBraidedEquivalent {B B' : Type 1} [Category.{0} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [Category.{0} B']
    [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B'] {A : Type 1}
    [Category.{0} A] [Preadditive A] [Linear ℂ A] {m : MonoidalLeftAction B' A}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hB : IsBraidedEquivalent ℂ B B')
    (h : IsCocentreModule B' A Φ m) : ∃ m', IsCocentreModule B A Φ m' := by
  obtain ⟨U, hU, hUT, hUE⟩ := hB
  obtain ⟨r, e, G, hG, ι, hl, hT, hE, hM, hnat, hbr, hass, hun⟩ := h
  have := hUT.additive
  have := hUT.linear
  let act' : MonoidalLeftAction B A := inferInstanceAs (MonoidalLeftAction B (RestrictAlong U A))
  have hM' : IsModuleCategory ℂ B A :=
    inferInstanceAs (IsModuleCategory ℂ B (RestrictAlong U A))
  let K := e.functor ⋙ DrinfeldCocenter.forget Φ.carrier
  let L := DrinfeldCenter.forget Φ.carrier
  have hleft {x x' : B'} (f : x ⟶ x') (a : A) :
      K.map (f ⊵ₗ a) ≫ (ι x' a).hom = (ι x a).hom ≫ L.map (G.map f) ▷ K.obj a := by
    have h := hnat f (𝟙 a)
    rw [actionHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      tensorHom_id] at h
    exact h
  refine ⟨act', r, e, U ⋙ G, inferInstance, fun b a => ι (U.obj b) a, hl, hUT.comp hT,
    inferInstance, hM', fun {b b' a a'} f g => ?_, fun b a X => hbr (U.obj b) a X,
    fun b b' a => ?_, fun a => ?_⟩
  · have h : f ⊙ₗₘ g = U.map f ⊙ₗₘ g :=
      (actionHom_def f g).trans (actionHom_def (U.map f) g).symm
    exact (congrArg (fun t => K.map t ≫ _) h).trans (hnat (U.map f) g)
  · let X : L.obj (G.obj (U.obj b ⊗ U.obj b')) ⊗ K.obj a ⟶
        L.obj (G.obj (U.obj b)) ⊗ L.obj (G.obj (U.obj b')) ⊗ K.obj a :=
      L.map (δ G (U.obj b) (U.obj b')) ▷ K.obj a ≫ (α_ _ _ _).hom
    have h : K.map (αₗ (U.obj b) (U.obj b') a).hom ≫ (ι (U.obj b) (U.obj b' ⊙ₗ a)).hom ≫
      L.obj (G.obj (U.obj b)) ◁ (ι (U.obj b') a).hom = (ι _ a).hom ≫ X := hass _ _ a
    have hX : L.map (δ (U ⋙ G) b b') ▷ K.obj a ≫ (α_ _ _ _).hom =
        L.map (G.map (δ U b b')) ▷ K.obj a ≫ X := by
      rw [comp_δ, L.map_comp, comp_whiskerRight]
      exact Category.assoc _ _ _
    change K.map (δ U b b' ⊵ₗ a ≫ (αₗ (U.obj b) (U.obj b') a).hom) ≫
        (ι (U.obj b) (U.obj b' ⊙ₗ a)).hom ≫ L.obj (G.obj (U.obj b)) ◁ (ι (U.obj b') a).hom = _
    rw [K.map_comp, Category.assoc, h, reassoc_of% hleft]
    exact congrArg (_ ≫ ·) hX.symm
  · let X : L.obj (G.obj (𝟙_ B')) ⊗ K.obj a ⟶ K.obj a := L.map (η G) ▷ K.obj a ≫ (λ_ _).hom
    have h : K.map (λₗ a).hom = (ι (𝟙_ B') a).hom ≫ X := hun a
    have hX : L.map (η (U ⋙ G)) ▷ K.obj a ≫ (λ_ _).hom = L.map (G.map (η U)) ▷ K.obj a ≫ X := by
      rw [comp_η, L.map_comp, comp_whiskerRight]
      exact Category.assoc _ _ _
    change K.map (η U ⊵ₗ a ≫ (λₗ a).hom) = _
    rw [K.map_comp, h, reassoc_of% hleft]
    exact congrArg (_ ≫ ·) hX.symm

end FurtherNotions

end
