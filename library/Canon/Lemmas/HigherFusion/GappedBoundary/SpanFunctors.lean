/-
Functors of two variables read off spans of categories.
-/
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Products.Bifunctor
import Mathlib.CategoryTheory.Equivalence

/-!
# Functors of two variables along spans of categories

When two functors `α : K ⥤ A` and `β : K ⥤ B` are together an equivalence to pairs, a third
functor `γ : K ⥤ D` is a functor of two variables `C : A × B ⥤ D` with `(α, β) ⋙ C ≅ γ`.
Comparisons between functors of two variables of this kind come from comparisons at the apexes.

* `HigherFusion.isoOfPrecomp`: isomorphisms descend along equivalences.
* `HigherFusion.spanMapIso`: naturality in the span.
* `HigherFusion.spanInterchangeIso`: interchange with compositions of the legs.
* `HigherFusion.spanAssocIso`: associativity from spans over triples.
* `HigherFusion.spanUnitIso`: a section with constant second leg gives a unit.
-/

namespace HigherFusion

open CategoryTheory

variable {K : Type*} [Category K] {A : Type*} [Category A] {B : Type*} [Category B]
  {D : Type*} [Category D]

/-- Morphisms of pairs compose componentwise. -/
theorem mkHom_comp {a a' a'' : A} {b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : Prod.mkHom f g ≫ Prod.mkHom f' g' = Prod.mkHom (f ≫ f') (g ≫ g') :=
  rfl

/-- An isomorphism after an equivalence is an isomorphism. -/
noncomputable def isoOfPrecomp (E : K ⥤ A) [E.IsEquivalence] {F G : A ⥤ D} (i : E ⋙ F ≅ E ⋙ G) :
    F ≅ G :=
  ((Functor.whiskeringLeft K A D).obj E).preimageIso i

/-- Functors on pairs are natural in the span. -/
noncomputable def spanMapIso {K' : Type*} [Category K'] {A' : Type*} [Category A']
    {B' : Type*} [Category B'] {D' : Type*} [Category D'] {α : K ⥤ A} {β : K ⥤ B} {γ : K ⥤ D}
    [(α.prod' β).IsEquivalence] {C : A × B ⥤ D} (iC : α.prod' β ⋙ C ≅ γ) {α' : K' ⥤ A'}
    {β' : K' ⥤ B'} {γ' : K' ⥤ D'} {C' : A' × B' ⥤ D'} (iC' : α'.prod' β' ⋙ C' ≅ γ') (p : K ⥤ K')
    {a : A ⥤ A'} {b : B ⥤ B'} {d : D ⥤ D'} (ea : α ⋙ a ≅ p ⋙ α') (eb : β ⋙ b ≅ p ⋙ β')
    (ed : γ ⋙ d ≅ p ⋙ γ') : a.prod b ⋙ C' ≅ C ⋙ d :=
  isoOfPrecomp (α.prod' β)
    (NatIso.ofComponents
      (fun w => C'.mapIso ((ea.app w).prod (eb.app w)) ≪≫ iC'.app (p.obj w) ≪≫ (ed.app w).symm ≪≫
        d.mapIso (iC.app w).symm)
      fun {w w'} f => by
        have h₁ := iC'.hom.naturality (p.map f)
        have h₂ := ed.inv.naturality f
        have h₃ := iC.inv.naturality f
        have h₄ := ea.hom.naturality f
        have h₅ := eb.hom.naturality f
        simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_obj, Functor.prod'_map,
          Functor.prod_obj, Functor.prod_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          Iso.app_hom, Iso.app_inv, Iso.prod_hom, Category.assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
        rw [← C'.map_comp_assoc, prod_comp, h₄, h₅, ← mkHom_comp, C'.map_comp_assoc,
          reassoc_of% h₁, reassoc_of% h₂, ← d.map_comp, h₃, d.map_comp])

section Interchange

variable {K' : Type*} [Category K'] {A' : Type*} [Category A'] {B' : Type*} [Category B']
  {D' : Type*} [Category D'] {K'' : Type*} [Category K''] {A'' : Type*} [Category A'']
  {B'' : Type*} [Category B''] {D'' : Type*} [Category D'']

/-- The shuffle of two pairs. -/
abbrev pairShuffle : (A × B) × (A' × B') ⥤ (A × A') × (B × B') :=
  ((CategoryTheory.Prod.fst A B).prod (CategoryTheory.Prod.fst A' B')).prod'
    ((CategoryTheory.Prod.snd A B).prod (CategoryTheory.Prod.snd A' B'))

variable {α : K ⥤ A} {β : K ⥤ B} {γ : K ⥤ D} [(α.prod' β).IsEquivalence]
  {α' : K' ⥤ A'} {β' : K' ⥤ B'} {γ' : K' ⥤ D'} [(α'.prod' β').IsEquivalence]
  {α'' : K'' ⥤ A''} {β'' : K'' ⥤ B''} {γ'' : K'' ⥤ D''}
  {C : A × B ⥤ D} {C' : A' × B' ⥤ D'} {C'' : A'' × B'' ⥤ D''}
  {CA : A × A' ⥤ A''} {CB : B × B' ⥤ B''} {CD : D × D' ⥤ D''}
  {W : Type*} [Category W] {c : W ⥤ K} {c' : W ⥤ K'} {c'' : W ⥤ K''} [(c.prod' c').IsEquivalence]

/-- The interchange of two compositions that share an apex. -/
noncomputable def spanInterchangeIso (iC : α.prod' β ⋙ C ≅ γ) (iC' : α'.prod' β' ⋙ C' ≅ γ')
    (iC'' : α''.prod' β'' ⋙ C'' ≅ γ'') (iA : (c ⋙ α).prod' (c' ⋙ α') ⋙ CA ≅ c'' ⋙ α'')
    (iB : (c ⋙ β).prod' (c' ⋙ β') ⋙ CB ≅ c'' ⋙ β'')
    (iD : (c ⋙ γ).prod' (c' ⋙ γ') ⋙ CD ≅ c'' ⋙ γ'') :
    C.prod C' ⋙ CD ≅ pairShuffle ⋙ CA.prod CB ⋙ C'' :=
  have : ((α.prod' β).prod (α'.prod' β')).IsEquivalence :=
    ((α.prod' β).asEquivalence.prod (α'.prod' β').asEquivalence).isEquivalence_functor
  isoOfPrecomp (c.prod' c' ⋙ (α.prod' β).prod (α'.prod' β'))
    (NatIso.ofComponents
      (fun w => CD.mapIso ((iC.app (c.obj w)).prod (iC'.app (c'.obj w))) ≪≫ iD.app w ≪≫
        (C''.mapIso ((iA.app w).prod (iB.app w)) ≪≫ iC''.app (c''.obj w)).symm)
      fun {w w'} f => by
        have h₁ := iC.hom.naturality (c.map f)
        have h₁' := iC'.hom.naturality (c'.map f)
        have h₂ := iD.hom.naturality f
        have h₃ := iC''.inv.naturality (c''.map f)
        have h₄ := iA.inv.naturality f
        have h₅ := iB.inv.naturality f
        simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_obj, Functor.prod'_map,
          Functor.prod_obj, Functor.prod_map, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
          Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Iso.prod_hom,
          Iso.prod_inv, pairShuffle, CategoryTheory.Prod.fst_map, CategoryTheory.Prod.snd_map,
          CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.snd_obj, Category.assoc]
          at h₁ h₁' h₂ h₃ h₄ h₅ ⊢
        rw [← CD.map_comp_assoc, prod_comp, h₁, h₁', ← mkHom_comp, CD.map_comp_assoc,
          reassoc_of% h₂, reassoc_of% h₃, ← C''.map_comp, prod_comp, h₄, h₅, ← mkHom_comp,
          C''.map_comp])

end Interchange

section Assoc

variable {E : Type*} [Category E] {AB : Type*} [Category AB] {BE : Type*} [Category BE]
  {K₃ : Type*} [Category K₃] {K₂ : Type*} [Category K₂] {K₁ : Type*} [Category K₁]
  {K₀ : Type*} [Category K₀] {T : Type*} [Category T]
  {α₃ : K₃ ⥤ A} {β₃ : K₃ ⥤ B} {γ₃ : K₃ ⥤ AB} {α₂ : K₂ ⥤ A} {β₂ : K₂ ⥤ BE} {γ₂ : K₂ ⥤ D}
  {α₁ : K₁ ⥤ AB} {β₁ : K₁ ⥤ E} {γ₁ : K₁ ⥤ D} {α₀ : K₀ ⥤ B} {β₀ : K₀ ⥤ E} {γ₀ : K₀ ⥤ BE}
  [(α₀.prod' β₀).IsEquivalence]
  {C₃ : A × B ⥤ AB} {C₂ : A × BE ⥤ D} {C₁ : AB × E ⥤ D} {C₀ : B × E ⥤ BE}
  {p₃ : T ⥤ K₃} {p₂ : T ⥤ K₂} {p₁ : T ⥤ K₁} {p₀ : T ⥤ K₀}
  [((p₃ ⋙ α₃).prod' p₀).IsEquivalence]

/-- Associativity of functors of two variables that come from spans with a common apex of
triples. -/
noncomputable def spanAssocIso (i₃ : α₃.prod' β₃ ⋙ C₃ ≅ γ₃) (i₂ : α₂.prod' β₂ ⋙ C₂ ≅ γ₂)
    (i₁ : α₁.prod' β₁ ⋙ C₁ ≅ γ₁) (i₀ : α₀.prod' β₀ ⋙ C₀ ≅ γ₀)
    (e₃₂ : p₃ ⋙ α₃ ≅ p₂ ⋙ α₂) (e₀₂ : p₀ ⋙ γ₀ ≅ p₂ ⋙ β₂) (e₀₃ : p₀ ⋙ α₀ ≅ p₃ ⋙ β₃)
    (e₃₁ : p₃ ⋙ γ₃ ≅ p₁ ⋙ α₁) (e₀₁ : p₀ ⋙ β₀ ≅ p₁ ⋙ β₁) (e₁₂ : p₁ ⋙ γ₁ ≅ p₂ ⋙ γ₂) :
    (𝟭 A).prod C₀ ⋙ C₂ ≅ prod.inverseAssociator A B E ⋙ C₃.prod (𝟭 E) ⋙ C₁ :=
  have : ((𝟭 A).prod (α₀.prod' β₀)).IsEquivalence :=
    ((CategoryTheory.Equivalence.refl (C := A)).prod
      (α₀.prod' β₀).asEquivalence).isEquivalence_functor
  let left : ((p₃ ⋙ α₃).prod' p₀ ⋙ (𝟭 A).prod (α₀.prod' β₀)) ⋙ (𝟭 A).prod C₀ ⋙ C₂ ≅
      p₂ ⋙ γ₂ :=
    NatIso.ofComponents
      (fun t => C₂.mapIso ((e₃₂.app t).prod (i₀.app (p₀.obj t) ≪≫ e₀₂.app t)) ≪≫
        i₂.app (p₂.obj t))
      fun {t t'} f => by
        have h₁ := i₀.hom.naturality (p₀.map f)
        have h₂ := e₃₂.hom.naturality f
        have h₃ := e₀₂.hom.naturality f
        have h₄ := i₂.hom.naturality (p₂.map f)
        simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_obj, Functor.prod'_map,
          Functor.prod_obj, Functor.prod_map, Functor.id_obj, Functor.id_map, Iso.trans_hom,
          Functor.mapIso_hom, Iso.app_hom, Iso.prod_hom, Category.assoc] at h₁ h₂ h₃ h₄ ⊢
        rw [← C₂.map_comp_assoc, prod_comp, h₂, reassoc_of% h₁, h₃,
          ← Category.assoc (i₀.hom.app _), ← mkHom_comp, C₂.map_comp_assoc, h₄]
  let right : ((p₃ ⋙ α₃).prod' p₀ ⋙ (𝟭 A).prod (α₀.prod' β₀)) ⋙
      prod.inverseAssociator A B E ⋙ C₃.prod (𝟭 E) ⋙ C₁ ≅ p₁ ⋙ γ₁ :=
    NatIso.ofComponents
      (fun t => C₁.mapIso ((C₃.mapIso ((Iso.refl (α₃.obj (p₃.obj t))).prod (e₀₃.app t)) ≪≫
          i₃.app (p₃.obj t) ≪≫ e₃₁.app t).prod (e₀₁.app t)) ≪≫ i₁.app (p₁.obj t))
      fun {t t'} f => by
        have h₁ := i₁.hom.naturality (p₁.map f)
        have h₂ := e₀₃.hom.naturality f
        have h₃ := i₃.hom.naturality (p₃.map f)
        have h₄ := e₃₁.hom.naturality f
        have h₅ := e₀₁.hom.naturality f
        dsimp at h₁ h₂ h₃ h₄ h₅
        change C₁.map (Prod.mkHom (C₃.map (Prod.mkHom (α₃.map (p₃.map f)) (α₀.map (p₀.map f))))
              (β₀.map (p₀.map f))) ≫
            C₁.map (Prod.mkHom (C₃.map (Prod.mkHom (𝟙 _) (e₀₃.hom.app t')) ≫
              i₃.hom.app _ ≫ e₃₁.hom.app t') (e₀₁.hom.app t')) ≫ i₁.hom.app (p₁.obj t') =
          (C₁.map (Prod.mkHom (C₃.map (Prod.mkHom (𝟙 _) (e₀₃.hom.app t)) ≫
              i₃.hom.app _ ≫ e₃₁.hom.app t) (e₀₁.hom.app t)) ≫ i₁.hom.app (p₁.obj t)) ≫
            γ₁.map (p₁.map f)
        rw [← C₁.map_comp_assoc, mkHom_comp, ← C₃.map_comp_assoc, mkHom_comp, Category.comp_id,
          h₂, ← Category.id_comp (α₃.map (p₃.map f)), ← mkHom_comp (𝟙 _) (α₃.map _),
              C₃.map_comp_assoc,
          reassoc_of% h₃, h₄, h₅, Category.assoc, ← h₁, ← C₁.map_comp_assoc, mkHom_comp,
          Category.assoc, Category.assoc]
  isoOfPrecomp ((p₃ ⋙ α₃).prod' p₀ ⋙ (𝟭 A).prod (α₀.prod' β₀))
    (left ≪≫ e₁₂.symm ≪≫ right.symm)

end Assoc

/-- A section of the first leg whose second leg is constant and whose third leg is the identity
makes that constant a unit. -/
def spanUnitIso {α : K ⥤ A} {β : K ⥤ B} {γ : K ⥤ A} {C : A × B ⥤ A} (iC : α.prod' β ⋙ C ≅ γ)
    (w : A ⥤ K) (eα : w ⋙ α ≅ 𝟭 A) (e : B) (eβ : w ⋙ β ≅ (Functor.const A).obj e)
    (eγ : w ⋙ γ ≅ 𝟭 A) : Prod.sectL A e ⋙ C ≅ 𝟭 A :=
  NatIso.ofComponents
    (fun a => C.mapIso ((eα.app a).prod (eβ.app a)).symm ≪≫ iC.app (w.obj a) ≪≫ eγ.app a)
    fun {a a'} f => by
      have h₁ := eα.inv.naturality f
      have h₂ := eβ.inv.naturality f
      have h₃ := iC.hom.naturality (w.map f)
      have h₄ := eγ.hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_obj, Functor.prod'_map,
        Functor.id_obj, Functor.id_map, Functor.const_obj_obj, Functor.const_obj_map]
        at h₁ h₂ h₃ h₄
      simp only [Functor.comp_obj, Functor.comp_map, Prod.sectL_map, Functor.id_map,
        Iso.trans_hom, Iso.app_hom, Category.assoc]
      change C.map (Prod.mkHom f (𝟙 e)) ≫ C.map (Prod.mkHom (eα.inv.app a') (eβ.inv.app a')) ≫
          iC.hom.app (w.obj a') ≫ eγ.hom.app a' =
        C.map (Prod.mkHom (eα.inv.app a) (eβ.inv.app a)) ≫
          iC.hom.app (w.obj a) ≫ eγ.hom.app a ≫ f
      rw [← C.map_comp_assoc, mkHom_comp, h₁, h₂, ← mkHom_comp, C.map_comp_assoc,
        reassoc_of% h₃, h₄]

/-- A section of the second leg whose first leg is constant and whose third leg is the identity
makes that constant a unit. -/
def spanUnitIso' {α : K ⥤ A} {β : K ⥤ B} {γ : K ⥤ B} {C : A × B ⥤ B} (iC : α.prod' β ⋙ C ≅ γ)
    (w : B ⥤ K) (eβ : w ⋙ β ≅ 𝟭 B) (e : A) (eα : w ⋙ α ≅ (Functor.const B).obj e)
    (eγ : w ⋙ γ ≅ 𝟭 B) : Prod.sectR e B ⋙ C ≅ 𝟭 B :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      Prod.sectR e B ≅ Prod.sectL B e ⋙ CategoryTheory.Prod.swap B A) C ≪≫
          Functor.associator _ _ _ ≪≫
    spanUnitIso (C := CategoryTheory.Prod.swap B A ⋙ C)
      (Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
        β.prod' α ⋙ CategoryTheory.Prod.swap B A ≅ α.prod' β) C ≪≫ iC) w eβ e eα eγ

end HigherFusion
