/-
Pasting a cell of a monoidal homomorphism with the cells of an identity homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite

/-!
# Cells pasted with identity cells

The pastings that occur in the two unit laws for composites of monoidal homomorphisms, over an
arbitrary bicategory: a cell pasted on either side with the corresponding cell of an identity
homomorphism is that cell, up to unitors and unit constraints.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.CompositeWithIdentity

/-- A braiding square pasted after the identity square, through the identity homomorphism, is that
square up to unitors. -/
theorem braidPaste_id_right {B : Type u₁} [Bicategory.{w₁, v₁} B] {s t p q : B} {b : s ⟶ t}
    {h₁ : s ⟶ p} {h₂ : t ⟶ q} {d : p ⟶ q} (u : b ≫ h₂ ≅ h₁ ≫ d) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (idNat b) h₂ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 s) ((Pseudofunctor.id B).mapSquare u) ≪≫ (α_ _ _ _).symm).hom ≫
      (λ_ h₁).hom ▷ d = b ◁ (λ_ h₂).hom ≫ u.hom := by
  simp only [idNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  change ((α_ _ _ _).inv ≫ ((ρ_ b).hom ≫ (λ_ b).inv) ▷ h₂ ≫ (α_ _ _ _).hom ≫
    𝟙 s ◁ (𝟙 _ ≫ u.hom ≫ 𝟙 _) ≫ (α_ _ _ _).inv) ≫ (λ_ h₁).hom ▷ d = _
  bicategory

/-- A braiding square followed by the image of an identity square is that square up to the unit
constraints of the homomorphism. -/
theorem braidPaste_id_left {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {s t : C} {p q : B} {b : s ⟶ t} {c : p ⟶ q}
    {h₁ : s ⟶ F.obj p} {h₂ : t ⟶ F.obj q} (v : b ≫ h₂ ≅ h₁ ≫ F.map c) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso v (F.map (𝟙 q)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso h₁ (F.mapSquare (idNat c)) ≪≫ (α_ _ _ _).symm).hom ≫
      (h₁ ◁ (F.mapId p).hom ≫ (ρ_ h₁).hom) ▷ F.map c =
    b ◁ (h₂ ◁ (F.mapId q).hom ≫ (ρ_ h₂).hom) ≫ v.hom := by
  have hl : F.map₂ (λ_ c).inv = (λ_ (F.map c)).inv ≫ (F.mapId p).inv ▷ F.map c ≫
      (F.mapComp (𝟙 p) c).inv := by
    rw [← cancel_epi (F.map₂ (λ_ c).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_left_unitor]
  simp only [idNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_right_unitor, hl, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    comp_whiskerRight, whisker_assoc]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (v.hom ▷ F.map (𝟙 q) ≫ (h₁ ≫ F.map c) ◁ (F.mapId q).hom) ⊗≫
    h₁ ◁ ((F.mapId p).inv ≫ (F.mapId p).hom) ▷ F.map c ⊗≫ 𝟙 _) ?_ ?_
  · simp [bicategoricalComp]
  rw [← whisker_exchange, Iso.inv_hom_id]
  bicategory

/-- A left unit cell pasted after that of the identity homomorphism is that cell, once the
comparison `n` removes the identity factor. -/
theorem unitPaste_left {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q y a : B} {t₀ : P ⟶ P}
    {t t' : P ⟶ Q} {h : Q ⟶ y} {l : y ⟶ a} {l' : P ⟶ a} (e : t₀ ≅ 𝟙 P) (g : l' ≅ t ≫ h ≫ l)
    {g' : l' ≅ t ≫ h ≫ l} (hg : g'.hom = g.hom)
    (m : t₀ ≫ t ≅ t') (n : t' ≅ t) (hm : m.hom ≫ n.hom = e.hom ▷ t ≫ (λ_ t).hom) :
    (((λ_ l').symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso e.symm _) ≪≫
      whiskerLeftIso t₀ (whiskerLeftIso (𝟙 P) g') ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso (ρ_ t ≪≫ (λ_ t).symm).symm (h ≫ l)) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso m _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm).hom ≫
      n.hom ▷ ((𝟙 Q ≫ h) ≫ l) ≫ t ◁ (λ_ h).hom ▷ l = g.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [hg, whisker_exchange_assoc, ← comp_whiskerRight_assoc, hm]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (e.inv ▷ l' ≫ t₀ ◁ g.hom) ⊗≫ e.hom ▷ (t ≫ h ≫ l) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ g.hom ⊗≫ (e.inv ≫ e.hom) ▷ (t ≫ h ≫ l) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [Iso.inv_hom_id]
  bicategory

/-- The identity homomorphism splits an image into three by identities. -/
theorem mapComp₃_id_hom {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d : B} {f : a ⟶ b}
    {g : b ⟶ c} {h : c ⟶ d} {l : a ⟶ d} (e : l ≅ f ≫ g ≫ h) :
    ((Pseudofunctor.id B).map₂Iso e ≪≫ (Pseudofunctor.id B).mapComp₃ f g h).hom = e.hom := by
  change e.hom ≫ 𝟙 _ ≫ f ◁ 𝟙 _ = e.hom
  simp

/-- The identity homomorphism joins three images by identities. -/
theorem mapComp₃_id_inv {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d : B} {f : a ⟶ b}
    {g : b ⟶ c} {h : c ⟶ d} {l : a ⟶ d} (e : f ≫ g ≫ h ≅ l) :
    (((Pseudofunctor.id B).mapComp₃ f g h).symm ≪≫ (Pseudofunctor.id B).map₂Iso e).hom = e.hom := by
  change (f ◁ 𝟙 _ ≫ 𝟙 _) ≫ e.hom = e.hom
  simp

/-- Merging `1 ⊗ 1` with `i ⊗ 1` and removing the identity factor is the unit constraint of the
tensor. -/
theorem tensorator_idLeft {B : Type u₁} [Bicategory.{w₁, v₁} B] (T : B × B ⥤ᵖ B) {z x a : B}
    (i : z ⟶ x) :
    (whiskerLeftIso (T.map (𝟙 z ×ₘ 𝟙 a))
        (T.map₂Iso (Iso.prod (Iso.refl i) (Iso.refl (𝟙 a)) : (i ×ₘ 𝟙 a) ≅ (i ×ₘ 𝟙 a))) ≪≫
      tensorator T (𝟙 z) i (𝟙 a) (𝟙 a) ≪≫
      T.map₂Iso (Iso.prod (Iso.refl (𝟙 z ≫ i)) (λ_ (𝟙 a)) :
        ((𝟙 z ≫ i) ×ₘ (𝟙 a ≫ 𝟙 a)) ≅ ((𝟙 z ≫ i) ×ₘ 𝟙 a))).hom ≫
      (T.map₂Iso (Iso.prod (λ_ i) (Iso.refl (𝟙 a)) : ((𝟙 z ≫ i) ×ₘ 𝟙 a) ≅ (i ×ₘ 𝟙 a))).hom =
    (T.mapId (z, a)).hom ▷ T.map (i ×ₘ 𝟙 a) ≫ (λ_ _).hom := by
  change (_ ◁ T.map₂ (𝟙 (i ×ₘ 𝟙 a)) ≫ (T.mapComp (𝟙 (z, a)) (i ×ₘ 𝟙 a)).inv ≫
    T.map₂ ((𝟙 (𝟙 z ≫ i)) ×ₘ (λ_ (𝟙 a)).hom)) ≫ T.map₂ ((λ_ i).hom ×ₘ 𝟙 (𝟙 a)) = _
  rw [T.map₂_id, whiskerLeft_id, Category.id_comp, Category.assoc, ← T.map₂_comp]
  refine (congrArg ((T.mapComp (𝟙 (z, a)) (i ×ₘ 𝟙 a)).inv ≫ ·) (congrArg T.map₂
    (show _ = (λ_ (i ×ₘ 𝟙 a)).hom from ?_))).trans ?_
  · exact Prod.ext (Category.id_comp _) (Category.comp_id _)
  · rw [T.map₂_left_unitor, Iso.inv_hom_id_assoc]

/-- A right unit cell pasted before that of the identity homomorphism is that cell, once the
comparison `n` removes the identity factor. -/
theorem unitPaste_right {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q y a : B} {t₀ : P ⟶ P}
    {t t' : P ⟶ Q} {h : Q ⟶ y} {l : y ⟶ a} {r : P ⟶ a} (e : t₀ ≅ 𝟙 P) (d : t ≫ h ≫ l ≅ r)
    {d' : t ≫ h ≫ l ≅ r} (hd : d'.hom = d.hom) (m : t' ≅ t₀ ≫ t) (n : t' ≅ t)
    (hm : m.hom ≫ e.hom ▷ t ≫ (λ_ t).hom = n.hom) :
    (whiskerRightIso m ((𝟙 Q ≫ h) ≫ l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso t₀ (whiskerLeftIso t (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso t₀ (whiskerRightIso (ρ_ t ≪≫ (λ_ t).symm) (h ≫ l)) ≪≫
      whiskerLeftIso t₀ (α_ _ _ _) ≪≫
      whiskerLeftIso t₀ (whiskerLeftIso (𝟙 P) d') ≪≫
      (whiskerRightIso e _ ≪≫ λ_ _ ≪≫ λ_ r)).hom =
      n.hom ▷ ((𝟙 Q ≫ h) ≫ l) ≫ t ◁ (λ_ h).hom ▷ l ≫ d.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hd, ← hm]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (h ≫ l) ⊗≫ (t₀ ◁ d.hom ≫ e.hom ▷ r) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange]
  bicategory

/-- Splitting `1 ⊗ (1 ≫ i)` and removing `1 ⊗ 1` by the unit constraint is the unitor of `i`. -/
theorem tensorator_idRight {B : Type u₁} [Bicategory.{w₁, v₁} B] (T : B × B ⥤ᵖ B) {z x a : B}
    (i : z ⟶ x) :
    (T.map₂Iso (Iso.prod (λ_ (𝟙 a)).symm (Iso.refl (𝟙 z ≫ i)) :
        (𝟙 a ×ₘ (𝟙 z ≫ i)) ≅ ((𝟙 a ≫ 𝟙 a) ×ₘ (𝟙 z ≫ i))) ≪≫
      (tensorator T (𝟙 a) (𝟙 a) (𝟙 z) i).symm ≪≫
      whiskerLeftIso (T.map (𝟙 a ×ₘ 𝟙 z))
        (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (Iso.refl i) : (𝟙 a ×ₘ i) ≅ (𝟙 a ×ₘ i)))).hom ≫
      (T.mapId (a, z)).hom ▷ T.map (𝟙 a ×ₘ i) ≫ (λ_ _).hom =
    (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (λ_ i) : (𝟙 a ×ₘ (𝟙 z ≫ i)) ≅ (𝟙 a ×ₘ i))).hom := by
  change (T.map₂ ((λ_ (𝟙 a)).inv ×ₘ 𝟙 (𝟙 z ≫ i)) ≫ (T.mapComp (𝟙 (a, z)) (𝟙 a ×ₘ i)).hom ≫
    _ ◁ T.map₂ (𝟙 (𝟙 a ×ₘ i))) ≫ _ = T.map₂ ((𝟙 (𝟙 a)) ×ₘ (λ_ i).hom)
  rw [T.map₂_id, whiskerLeft_id, Category.comp_id, Category.assoc, ← T.map₂_left_unitor,
    ← T.map₂_comp]
  exact congrArg T.map₂ (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))

/-- An associativity cell pasted with that of the identity homomorphism is that cell, once the
comparisons `n₀`, `n₁` remove the identity factors. -/
theorem omegaPaste_id {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {P Q R S P' Q' : B} {t₀ : P ⟶ P} {t t' : P ⟶ Q} {h : Q ⟶ R} {l : R ⟶ S} {a : P ⟶ P'}
    {t₁ : P' ⟶ P'} {v v' : P' ⟶ Q'} {w : Q' ⟶ S} (e₀ : t₀ ≅ 𝟙 P) (e₁ : t₁ ≅ 𝟙 P')
    (g : t ≫ h ≫ l ≅ a ≫ v ≫ w) {g' : t ≫ h ≫ l ≅ a ≫ v ≫ w} (hg : g'.hom = g.hom)
    (m₀ : t' ≅ t₀ ≫ t) (n₀ : t' ≅ t) (h₀ : m₀.hom ≫ e₀.hom ▷ t ≫ (λ_ t).hom = n₀.hom)
    (p : t ≅ t) (hp : p.hom = 𝟙 t)
    (m₁ : t₁ ≫ v ≅ v') (n₁ : v' ≅ v) (h₁ : m₁.hom ≫ n₁.hom = e₁.hom ▷ v ≫ (λ_ v).hom) :
    (whiskerRightIso m₀ ((𝟙 Q ≫ h) ≫ l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso t₀ (whiskerLeftIso t (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso t₀ (whiskerRightIso (whiskerRightIso p (𝟙 Q) ≪≫ (ρ_ t ≪≫ (λ_ t).symm))
        (h ≫ l)) ≪≫
      whiskerLeftIso t₀ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso (t₀ ≫ 𝟙 P) g' ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso t₀ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerRightIso e₀ _ ≪≫ λ_ _ ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫
        whiskerLeftIso a (e₁.symm ≪≫ (ρ_ t₁).symm)) (v ≫ w) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso a (α_ _ _ _) ≪≫
      whiskerLeftIso a (whiskerLeftIso t₁ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (ρ_ v ≪≫ (λ_ v).symm).symm w)) ≪≫
      whiskerLeftIso a (whiskerLeftIso t₁ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso a (whiskerRightIso m₁ _)).hom ≫
      a ◁ (n₁.hom ▷ (𝟙 Q' ≫ w) ≫ v ◁ (λ_ w).hom) =
    n₀.hom ▷ ((𝟙 Q ≫ h) ≫ l) ≫ t ◁ (λ_ h).hom ▷ l ≫ g.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, Category.assoc, whiskerLeft_comp]
  have k : ∀ {Z : B} (X : Q' ⟶ Z), a ◁ m₁.hom ▷ X ≫ a ◁ n₁.hom ▷ X =
      a ◁ (e₁.hom ▷ v ≫ (λ_ v).hom) ▷ X := fun X => by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, h₁]
  rw [hg, hp, reassoc_of% (k (𝟙 Q' ≫ w)), ← h₀]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m₀.hom ▷ (h ≫ l) ⊗≫ (t₀ ◁ g.hom ≫ e₀.hom ▷ (a ≫ v ≫ w)) ⊗≫
    a ◁ (e₁.inv ≫ e₁.hom) ▷ (v ≫ w) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange, Iso.inv_hom_id]
  bicategory

/-- The identity homomorphism splits source and target of an image by identities. -/
theorem mapComp₃_id_both {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c b' c' d : B} {f : a ⟶ b}
    {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (e : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') :
    (((Pseudofunctor.id B).mapComp₃ f g h).symm ≪≫ (Pseudofunctor.id B).map₂Iso e ≪≫
      (Pseudofunctor.id B).mapComp₃ f' g' h').hom = e.hom := by
  change (f ◁ 𝟙 _ ≫ 𝟙 _) ≫ e.hom ≫ 𝟙 _ ≫ f' ◁ 𝟙 _ = e.hom
  simp

/-- The tensor of two identity 2-cells is an identity. -/
theorem tensor_refl {B : Type u₁} [Bicategory.{w₁, v₁} B] (T : B × B ⥤ᵖ B) {a b c d : B}
    (f : a ⟶ c) (g : b ⟶ d) :
    (T.map₂Iso (Iso.prod (Iso.refl f) (Iso.refl g) : (f ×ₘ g) ≅ (f ×ₘ g))).hom = 𝟙 _ :=
  T.map₂_id (f ×ₘ g)

/-- Splitting `(1 ≫ i) ⊗ 1` and removing `1 ⊗ 1` by the unit constraint is the unitor of `i`. -/
theorem tensorator_left {B : Type u₁} [Bicategory.{w₁, v₁} B] (T : B × B ⥤ᵖ B) {z x a : B}
    (i : z ⟶ x) :
    (T.map₂Iso (Iso.prod (Iso.refl (𝟙 z ≫ i)) (λ_ (𝟙 a)).symm :
        ((𝟙 z ≫ i) ×ₘ 𝟙 a) ≅ ((𝟙 z ≫ i) ×ₘ (𝟙 a ≫ 𝟙 a))) ≪≫
      (tensorator T (𝟙 z) i (𝟙 a) (𝟙 a)).symm).hom ≫
      (T.mapId (z, a)).hom ▷ T.map (i ×ₘ 𝟙 a) ≫ (λ_ _).hom =
    (T.map₂Iso (Iso.prod (λ_ i) (Iso.refl (𝟙 a)) : ((𝟙 z ≫ i) ×ₘ 𝟙 a) ≅ (i ×ₘ 𝟙 a))).hom := by
  change (T.map₂ ((𝟙 (𝟙 z ≫ i)) ×ₘ (λ_ (𝟙 a)).inv) ≫ (T.mapComp (𝟙 (z, a)) (i ×ₘ 𝟙 a)).hom) ≫
    _ = T.map₂ ((λ_ i).hom ×ₘ 𝟙 (𝟙 a))
  rw [Category.assoc, ← T.map₂_left_unitor, ← T.map₂_comp]
  exact congrArg T.map₂ (Prod.ext (Category.id_comp _) (Iso.inv_hom_id _))

/-- Merging `1 ⊗ 1` with `1 ⊗ i` and removing the identity factor is the unit constraint of the
tensor. -/
theorem tensorator_right {B : Type u₁} [Bicategory.{w₁, v₁} B] (T : B × B ⥤ᵖ B) {z x a : B}
    (i : z ⟶ x) :
    (whiskerLeftIso (T.map (𝟙 a ×ₘ 𝟙 z))
        (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (Iso.refl i) : (𝟙 a ×ₘ i) ≅ (𝟙 a ×ₘ i))) ≪≫
      tensorator T (𝟙 a) (𝟙 a) (𝟙 z) i ≪≫
      T.map₂Iso (Iso.prod (λ_ (𝟙 a)) (Iso.refl (𝟙 z ≫ i)) :
        ((𝟙 a ≫ 𝟙 a) ×ₘ (𝟙 z ≫ i)) ≅ (𝟙 a ×ₘ (𝟙 z ≫ i)))).hom ≫
      (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (λ_ i) : (𝟙 a ×ₘ (𝟙 z ≫ i)) ≅ (𝟙 a ×ₘ i))).hom =
    (T.mapId (a, z)).hom ▷ T.map (𝟙 a ×ₘ i) ≫ (λ_ _).hom := by
  change (_ ◁ T.map₂ (𝟙 (𝟙 a ×ₘ i)) ≫ (T.mapComp (𝟙 (a, z)) (𝟙 a ×ₘ i)).inv ≫
    T.map₂ ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (𝟙 z ≫ i))) ≫ T.map₂ ((𝟙 (𝟙 a)) ×ₘ (λ_ i).hom) = _
  rw [T.map₂_id, whiskerLeft_id, Category.id_comp, Category.assoc, ← T.map₂_comp]
  refine (congrArg ((T.mapComp (𝟙 (a, z)) (𝟙 a ×ₘ i)).inv ≫ ·) (congrArg T.map₂
    (show _ = (λ_ (𝟙 a ×ₘ i)).hom from ?_))).trans ?_
  · exact Prod.ext (Category.comp_id _) (Category.id_comp _)
  · rw [T.map₂_left_unitor, Iso.inv_hom_id_assoc]

/-- A left unit cell followed by the image of a degenerate one is that cell, when the naturality
square `N` at an identity is the unit law and `G` collapses to the identity. -/
theorem unitPaste_left_of_naturality {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {a b c d : C} {l' : a ⟶ d}
    {x x' : a ⟶ b} {s : b ⟶ b} {κ : b ⟶ c} {t u : c ⟶ c} {l : c ⟶ d}
    (g : l' ≅ x ≫ κ ≫ l) (N : s ≫ κ ≅ κ ≫ t) (σ : s ⟶ 𝟙 b) (φ : t ⟶ 𝟙 c) (ψ : u ⟶ 𝟙 c)
    (hN : N.hom ≫ κ ◁ φ = σ ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv)
    (G : l ≅ t ≫ u ≫ l) (hG : G.hom ≫ φ ▷ (u ≫ l) ≫ (λ_ _).hom ≫ ψ ▷ l ≫ (λ_ l).hom = 𝟙 l)
    (m : x ≫ s ≅ x') (n : x' ≅ x) (hm : m.hom ≫ n.hom = x ◁ σ ≫ (ρ_ x).hom) :
    (g ≪≫ whiskerLeftIso x (whiskerLeftIso κ G) ≪≫ whiskerLeftIso x (α_ _ _ _).symm ≪≫
      whiskerLeftIso x (whiskerRightIso N.symm (u ≫ l)) ≪≫
      whiskerLeftIso x (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso m (κ ≫ u ≫ l) ≪≫ whiskerLeftIso x' (α_ _ _ _).symm).hom ≫
      n.hom ▷ ((κ ≫ u) ≫ l) ≫ x ◁ (κ ◁ ψ ≫ (ρ_ κ).hom) ▷ l = g.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hm]
  have hN' : N.inv ≫ σ ▷ κ ≫ (λ_ κ).hom = κ ◁ φ ≫ (ρ_ κ).hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc N.hom, hN]
    simp
  refine Eq.trans (b := g.hom ⊗≫ x ◁ κ ◁ G.hom ⊗≫
    x ◁ (N.inv ≫ σ ▷ κ ≫ (λ_ κ).hom) ▷ (u ≫ l) ⊗≫ x ◁ κ ◁ ψ ▷ l ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hN']
  refine Eq.trans (b := g.hom ⊗≫ x ◁ κ ◁ (G.hom ≫ φ ▷ (u ≫ l) ≫ (λ_ _).hom ≫ ψ ▷ l ≫ (λ_ l).hom)
    ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hG]
  bicategory

/-- The image of the left unit cell of the identity homomorphism collapses to the identity under
the unit constraints. -/
theorem mapGamma_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : B ⥤ᵖ C) {c d : B} {t : c ⟶ c} (e : t ≅ 𝟙 c) (l : c ⟶ d) :
    (F.map₂Iso ((λ_ l).symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso e.symm (𝟙 c ≫ l)) ≪≫
      F.mapComp₃ t (𝟙 c) l).hom ≫ (F.map₂ e.hom ≫ (F.mapId c).hom) ▷ (F.map (𝟙 c) ≫ F.map l) ≫
      (λ_ _).hom ≫ (F.mapId c).hom ▷ F.map l ≫ (λ_ _).hom = 𝟙 _ := by
  have hl : ∀ {a b : B} (f : a ⟶ b), F.map₂ (λ_ f).inv = (λ_ (F.map f)).inv ≫
      (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv := by
    intro a b f
    rw [← cancel_epi (F.map₂ (λ_ f).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_left_unitor]
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    whiskerRightIso_hom, hl, Pseudofunctor.map₂_whisker_right, Pseudofunctor.mapComp₃,
    whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have k : F.map₂ e.inv ≫ F.map₂ e.hom = 𝟙 _ := by rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
  rw [whisker_exchange_assoc (F.map₂ e.hom ≫ (F.mapId c).hom) (F.mapComp (𝟙 c) l).hom,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, reassoc_of% k,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  simp

/-- Merging `i ⊗ 1` with a tensor of two endomorphisms isomorphic to identities amounts to
collapsing that tensor by the unit constraint. -/
theorem tensorator_unit {B : Type u₂} [Bicategory.{w₂, v₂} B] (T : B × B ⥤ᵖ B) {z p a : B}
    (i : z ⟶ p) {j : p ⟶ p} {k : a ⟶ a} (φ : j ≅ 𝟙 p) (ψ : k ≅ 𝟙 a) :
    (whiskerLeftIso (T.map (i ×ₘ 𝟙 a))
        (T.map₂Iso (Iso.prod (Iso.refl j) ψ : (j ×ₘ k) ≅ (j ×ₘ 𝟙 a))) ≪≫
      tensorator T i j (𝟙 a) (𝟙 a) ≪≫
      T.map₂Iso (Iso.prod (Iso.refl (i ≫ j)) (λ_ (𝟙 a)) :
        ((i ≫ j) ×ₘ (𝟙 a ≫ 𝟙 a)) ≅ ((i ≫ j) ×ₘ 𝟙 a))).hom ≫
      (T.map₂Iso (Iso.prod (whiskerLeftIso i φ ≪≫ ρ_ i) (Iso.refl (𝟙 a)) :
        ((i ≫ j) ×ₘ 𝟙 a) ≅ (i ×ₘ 𝟙 a))).hom =
    T.map (i ×ₘ 𝟙 a) ◁ (T.map₂ (φ.hom ×ₘ ψ.hom) ≫ (T.mapId (p, a)).hom) ≫ (ρ_ _).hom := by
  change (T.map (i ×ₘ 𝟙 a) ◁ T.map₂ ((𝟙 j) ×ₘ ψ.hom) ≫ (T.mapComp (i ×ₘ 𝟙 a) (j ×ₘ 𝟙 a)).inv ≫
    T.map₂ ((𝟙 (i ≫ j)) ×ₘ (λ_ (𝟙 a)).hom)) ≫
    T.map₂ ((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ 𝟙 (𝟙 a)) = _
  have h : (((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ (λ_ (𝟙 a)).hom) :
      ((i ≫ j) ×ₘ (𝟙 a ≫ 𝟙 a)) ⟶ (i ×ₘ 𝟙 a)) =
      (i ×ₘ 𝟙 a) ◁ (φ.hom ×ₘ 𝟙 (𝟙 a)) ≫ (ρ_ (i ×ₘ 𝟙 a)).hom := by
    refine Prod.ext rfl ?_
    change (λ_ (𝟙 a)).hom = 𝟙 a ◁ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).hom
    simp [unitors_equal]
  have h' : ((𝟙 (i ≫ j)) ×ₘ (λ_ (𝟙 a)).hom) ≫
      ((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ 𝟙 (𝟙 a)) =
      (((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ (λ_ (𝟙 a)).hom) :
      ((i ≫ j) ×ₘ (𝟙 a ≫ 𝟙 a)) ⟶ (i ×ₘ 𝟙 a)) :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [Category.assoc, Category.assoc, ← T.map₂_comp]
  erw [h', h, T.map₂_comp, Pseudofunctor.map₂_whisker_left, T.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← T.map₂_comp]
  have h'' : (((𝟙 j) ×ₘ ψ.hom) ≫ (φ.hom ×ₘ 𝟙 (𝟙 a)) : (j ×ₘ k) ⟶ (𝟙 p ×ₘ 𝟙 a)) =
      (φ.hom ×ₘ ψ.hom) :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [whiskerLeft_comp, Category.assoc]
  erw [h'']

/-- A right unit cell preceded by the image of a degenerate one is that cell, when the naturality
square `N` at an identity is the unit law and `G` is a collapse to the identity. -/
theorem unitPaste_right_of_naturality {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {a b c d : C} {r : a ⟶ d}
    {x x' : a ⟶ b} {s : b ⟶ b} {κ : b ⟶ c} {t u : c ⟶ c} {l : c ⟶ d}
    (g : x ≫ κ ≫ l ≅ r) (N : s ≫ κ ≅ κ ≫ t) (σ : s ⟶ 𝟙 b) (φ : t ⟶ 𝟙 c) (ψ : u ⟶ 𝟙 c)
    (hN : N.hom ≫ κ ◁ φ = σ ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv)
    (G : t ≫ u ≫ l ≅ l) (hG : φ ▷ (u ≫ l) ≫ (λ_ _).hom ≫ ψ ▷ l ≫ (λ_ l).hom = G.hom)
    (m : x' ≅ x ≫ s) (n : x' ≅ x) (hm : m.hom ≫ x ◁ σ ≫ (ρ_ x).hom = n.hom) :
    (whiskerRightIso m ((κ ≫ u) ≫ l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso x (whiskerLeftIso s (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso x (whiskerRightIso N (u ≫ l)) ≪≫ whiskerLeftIso x (α_ _ _ _) ≪≫
      whiskerLeftIso x (whiskerLeftIso κ G) ≪≫ g).hom =
      n.hom ▷ ((κ ≫ u) ≫ l) ≫ x ◁ (κ ◁ ψ ≫ (ρ_ κ).hom) ▷ l ≫ g.hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← hG, ← hm]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (κ ≫ u ≫ l) ⊗≫
    x ◁ (N.hom ≫ κ ◁ φ) ▷ (u ≫ l) ⊗≫ x ◁ κ ◁ ψ ▷ l ⊗≫ g.hom) ?_ ?_
  · bicategory
  rw [hN]
  bicategory

/-- The image of the right unit cell of the identity homomorphism is the collapse by the unit
constraints. -/
theorem mapDelta_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : B ⥤ᵖ C) {c d : B} {t : c ⟶ c} (e : t ≅ 𝟙 c) (l : c ⟶ d) :
    (F.map₂ e.hom ≫ (F.mapId c).hom) ▷ (F.map (𝟙 c) ≫ F.map l) ≫
      (λ_ _).hom ≫ (F.mapId c).hom ▷ F.map l ≫ (λ_ _).hom =
    ((F.mapComp₃ t (𝟙 c) l).symm ≪≫
      F.map₂Iso (whiskerRightIso e (𝟙 c ≫ l) ≪≫ λ_ _ ≪≫ λ_ l)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    whiskerRightIso_hom, Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc (F.map₂ e.hom) (F.mapComp (𝟙 c) l).inv,
    whisker_exchange_assoc (F.mapId c).hom (F.mapComp (𝟙 c) l).inv]
  simp

/-- Splitting `1 ⊗ (i ≫ j)`, for `j` isomorphic to an identity, and collapsing the second factor
is the tensor of `i` with that isomorphism. -/
theorem tensorator_unit_split {B : Type u₂} [Bicategory.{w₂, v₂} B] (T : B × B ⥤ᵖ B) {z p a : B}
    (i : z ⟶ p) {j : p ⟶ p} {k : a ⟶ a} (φ : k ≅ 𝟙 a) (ψ : j ≅ 𝟙 p) :
    (T.map₂Iso (Iso.prod (λ_ (𝟙 a)).symm (Iso.refl (i ≫ j)) :
        (𝟙 a ×ₘ (i ≫ j)) ≅ ((𝟙 a ≫ 𝟙 a) ×ₘ (i ≫ j))) ≪≫
      (tensorator T (𝟙 a) (𝟙 a) i j).symm ≪≫
      whiskerLeftIso (T.map (𝟙 a ×ₘ i))
        (T.map₂Iso (Iso.prod φ.symm (Iso.refl j) : (𝟙 a ×ₘ j) ≅ (k ×ₘ j)))).hom ≫
      T.map (𝟙 a ×ₘ i) ◁ (T.map₂ (φ.hom ×ₘ ψ.hom) ≫ (T.mapId (a, p)).hom) ≫ (ρ_ _).hom =
    (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (whiskerLeftIso i ψ ≪≫ ρ_ i) :
        (𝟙 a ×ₘ (i ≫ j)) ≅ (𝟙 a ×ₘ i))).hom := by
  change (T.map₂ ((λ_ (𝟙 a)).inv ×ₘ 𝟙 (i ≫ j)) ≫ (T.mapComp (𝟙 a ×ₘ i) (𝟙 a ×ₘ j)).hom ≫
    T.map (𝟙 a ×ₘ i) ◁ T.map₂ (φ.inv ×ₘ 𝟙 j)) ≫ _ = T.map₂ ((𝟙 (𝟙 a)) ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom))
  have h₁ : ((φ.inv ×ₘ 𝟙 j) ≫ (φ.hom ×ₘ ψ.hom) : (𝟙 a ×ₘ j) ⟶ (𝟙 a ×ₘ 𝟙 p)) =
      ((𝟙 (𝟙 a)) ×ₘ ψ.hom) := Prod.ext φ.inv_hom_id (Category.id_comp _)
  have h₂ : (((𝟙 (𝟙 a)) ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom)) : (𝟙 a ×ₘ (i ≫ j)) ⟶ (𝟙 a ×ₘ i)) =
      ((λ_ (𝟙 a)).inv ×ₘ 𝟙 (i ≫ j)) ≫ ((𝟙 a ×ₘ i) ◁ (((𝟙 (𝟙 a)) ×ₘ ψ.hom) : (𝟙 a ×ₘ j) ⟶
        (𝟙 a ×ₘ 𝟙 p)) ≫
        (ρ_ (𝟙 a ×ₘ i)).hom) := by
    refine Prod.ext ?_ (Category.id_comp _).symm
    change 𝟙 (𝟙 a) = (λ_ (𝟙 a)).inv ≫ 𝟙 a ◁ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).hom
    simp
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← T.map₂_comp_assoc]
  erw [h₁, h₂, T.map₂_comp, T.map₂_comp, Pseudofunctor.map₂_whisker_left, T.map₂_right_unitor]
  simp only [Category.assoc, whiskerLeft_comp]
  erw [Iso.inv_hom_id_assoc]

/-- An associativity cell pasted with the image of a degenerate one is that cell, when the two
naturality squares at identities are unit laws and `G` exchanges the two collapses. -/
theorem omegaPaste_of_naturality {C : Type u₂} [Bicategory.{w₂, v₂} C] {P Q R S P' Q' : C}
    {x x' : P ⟶ Q} {s s₂ : Q ⟶ Q} {κ : Q ⟶ R} {t u : R ⟶ R} {l : R ⟶ S} {a : P ⟶ P'}
    {y y' : P' ⟶ Q'} {s' : Q' ⟶ Q'} {κ' : Q' ⟶ S} {t' u' : S ⟶ S}
    (g : x ≫ κ ≫ l ≅ a ≫ y ≫ κ') (N : s₂ ≫ κ ≅ κ ≫ t) (N' : s' ≫ κ' ≅ κ' ≫ t')
    (σ : s₂ ⟶ 𝟙 Q) (σ' : s' ⟶ 𝟙 Q') (φ : t ⟶ 𝟙 R) (ψ : u ⟶ 𝟙 R) (φ' : t' ⟶ 𝟙 S) (ψ' : u' ⟶ 𝟙 S)
    (hN : N.hom ≫ κ ◁ φ = σ ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv)
    (hN' : N'.hom ≫ κ' ◁ φ' = σ' ▷ κ' ≫ (λ_ κ').hom ≫ (ρ_ κ').inv)
    (G : t ≫ u ≫ l ≅ l ≫ t' ≫ u')
    (hG : G.hom ≫ l ◁ (φ' ▷ u' ≫ (λ_ u').hom ≫ ψ') ≫ (ρ_ l).hom =
      φ ▷ (u ≫ l) ≫ (λ_ _).hom ≫ ψ ▷ l ≫ (λ_ l).hom)
    (p : s ≅ s₂) (m : x' ≅ x ≫ s) (n : x' ≅ x)
    (hm : m.hom ≫ x ◁ (p.hom ≫ σ) ≫ (ρ_ x).hom = n.hom)
    (m' : y ≫ s' ≅ y') (n' : y' ≅ y) (hm' : m'.hom ≫ n'.hom = y ◁ σ' ≫ (ρ_ y).hom) :
    (whiskerRightIso m ((κ ≫ u) ≫ l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso x (whiskerLeftIso s (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso x (whiskerRightIso (whiskerRightIso p κ ≪≫ N) (u ≫ l)) ≪≫
      whiskerLeftIso x (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso (x ≫ κ) G ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso x (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso g (t' ≫ u') ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso a (α_ _ _ _) ≪≫
      whiskerLeftIso a (whiskerLeftIso y ((α_ _ _ _).symm ≪≫ whiskerRightIso N'.symm u')) ≪≫
      whiskerLeftIso a (whiskerLeftIso y (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso a (whiskerRightIso m' _)).hom ≫
      a ◁ (n'.hom ▷ (κ' ≫ u') ≫ y ◁ (κ' ◁ ψ' ≫ (ρ_ κ').hom)) =
    n.hom ▷ ((κ ≫ u) ≫ l) ≫ x ◁ (κ ◁ ψ ≫ (ρ_ κ).hom) ▷ l ≫ g.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp]
  have k : ∀ {Z : C} (X : Q' ⟶ Z), a ◁ m'.hom ▷ X ≫ a ◁ n'.hom ▷ X =
      a ◁ (y ◁ σ' ≫ (ρ_ y).hom) ▷ X := fun X => by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, hm']
  rw [reassoc_of% (k (κ' ≫ u')), ← hm]
  have hN₂ : N'.inv ≫ σ' ▷ κ' ≫ (λ_ κ').hom = κ' ◁ φ' ≫ (ρ_ κ').hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc N'.hom, hN']
    simp
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (κ ≫ u ≫ l) ⊗≫ x ◁ p.hom ▷ (κ ≫ u ≫ l) ⊗≫
    x ◁ N.hom ▷ (u ≫ l) ⊗≫ (x ≫ κ) ◁ G.hom ⊗≫ g.hom ▷ (t' ≫ u') ⊗≫
    a ◁ y ◁ (N'.inv ≫ σ' ▷ κ' ≫ (λ_ κ').hom) ▷ u' ⊗≫ a ◁ y ◁ κ' ◁ ψ' ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hN₂]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (κ ≫ u ≫ l) ⊗≫ x ◁ p.hom ▷ (κ ≫ u ≫ l) ⊗≫
    x ◁ N.hom ▷ (u ≫ l) ⊗≫ (x ≫ κ) ◁ G.hom ⊗≫
    (g.hom ▷ (t' ≫ u') ≫ (a ≫ y ≫ κ') ◁ (φ' ▷ u' ≫ (λ_ u').hom ≫ ψ')) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (κ ≫ u ≫ l) ⊗≫ x ◁ p.hom ▷ (κ ≫ u ≫ l) ⊗≫
    x ◁ N.hom ▷ (u ≫ l) ⊗≫
    (x ≫ κ) ◁ (G.hom ≫ l ◁ (φ' ▷ u' ≫ (λ_ u').hom ≫ ψ') ≫ (ρ_ l).hom) ⊗≫ g.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hG]
  refine Eq.trans (b := 𝟙 _ ⊗≫ m.hom ▷ (κ ≫ u ≫ l) ⊗≫ x ◁ p.hom ▷ (κ ≫ u ≫ l) ⊗≫
    x ◁ (N.hom ≫ κ ◁ φ) ▷ (u ≫ l) ⊗≫ x ◁ κ ◁ ψ ▷ l ⊗≫ g.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hN]
  bicategory

/-- The image of the associativity cell of the identity homomorphism exchanges the collapses at
its two ends. -/
theorem mapOmega_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : B ⥤ᵖ C) {c d : B} {t : c ⟶ c} {t' : d ⟶ d} (e : t ≅ 𝟙 c) (e' : t' ≅ 𝟙 d) (l : c ⟶ d) :
    ((F.mapComp₃ t (𝟙 c) l).symm ≪≫
      F.map₂Iso (whiskerRightIso e (𝟙 c ≫ l) ≪≫ λ_ _ ≪≫ λ_ l ≪≫ (ρ_ l).symm ≪≫
        whiskerLeftIso l (e'.symm ≪≫ (ρ_ t').symm)) ≪≫
      F.mapComp₃ l t' (𝟙 d)).hom ≫
      F.map l ◁ ((F.map₂ e'.hom ≫ (F.mapId d).hom) ▷ F.map (𝟙 d) ≫ (λ_ _).hom ≫ (F.mapId d).hom) ≫
      (ρ_ _).hom =
    (F.map₂ e.hom ≫ (F.mapId c).hom) ▷ (F.map (𝟙 c) ≫ F.map l) ≫
      (λ_ _).hom ≫ (F.mapId c).hom ▷ F.map l ≫ (λ_ _).hom := by
  have hr : ∀ {a b : B} (f : a ⟶ b), F.map₂ (ρ_ f).inv = (ρ_ (F.map f)).inv ≫
      F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv := by
    intro a b f
    rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_right_unitor]
  have ke : F.map₂ e'.inv ≫ F.map₂ e'.hom = 𝟙 _ := by
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
  have k : (F.mapId d).inv ≫ F.map₂ e'.inv ≫ (ρ_ (F.map t')).inv ≫ F.map t' ◁ (F.mapId d).inv ≫
      (F.map₂ e'.hom ≫ (F.mapId d).hom) ▷ F.map (𝟙 d) ≫ (λ_ _).hom ≫ (F.mapId d).hom = 𝟙 _ := by
    rw [whisker_exchange_assoc]
    simp [reassoc_of% ke, unitors_equal]
  replace k := congrArg (F.map l ◁ ·) k
  simp only [whiskerLeft_comp, whiskerLeft_id, comp_whiskerRight, Category.assoc] at k
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    whiskerRightIso_hom, whiskerLeftIso_hom, Pseudofunctor.map₂_left_unitor,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left, hr,
    Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% k, whisker_exchange_assoc (F.map₂ e.hom) (F.mapComp (𝟙 c) l).inv,
    whisker_exchange_assoc (F.mapId c).hom (F.mapComp (𝟙 c) l).inv]
  simp

/-- Splitting `(i ≫ j) ⊗ 1`, for `j` isomorphic to an identity, and collapsing the second factor
is the tensor of that isomorphism with the identity. -/
theorem tensorator_split_left {B : Type u₂} [Bicategory.{w₂, v₂} B] (T : B × B ⥤ᵖ B) {z p a : B}
    (i : z ⟶ p) {j : p ⟶ p} {k : a ⟶ a} (φ : j ≅ 𝟙 p) (ψ : k ≅ 𝟙 a) :
    (T.map₂Iso (Iso.prod (Iso.refl (i ≫ j)) (λ_ (𝟙 a)).symm :
        ((i ≫ j) ×ₘ 𝟙 a) ≅ ((i ≫ j) ×ₘ (𝟙 a ≫ 𝟙 a))) ≪≫
      (tensorator T i j (𝟙 a) (𝟙 a)).symm).hom ≫
      T.map (i ×ₘ 𝟙 a) ◁ ((T.map₂Iso (Iso.prod (Iso.refl j) ψ.symm : (j ×ₘ 𝟙 a) ≅ (j ×ₘ k))).hom ≫
        T.map₂ (φ.hom ×ₘ ψ.hom) ≫ (T.mapId (p, a)).hom) ≫ (ρ_ _).hom =
    (T.map₂Iso (Iso.prod (whiskerLeftIso i φ ≪≫ ρ_ i) (Iso.refl (𝟙 a)) :
        ((i ≫ j) ×ₘ 𝟙 a) ≅ (i ×ₘ 𝟙 a))).hom := by
  change (T.map₂ ((𝟙 (i ≫ j)) ×ₘ (λ_ (𝟙 a)).inv) ≫ (T.mapComp (i ×ₘ 𝟙 a) (j ×ₘ 𝟙 a)).hom) ≫
    T.map (i ×ₘ 𝟙 a) ◁ (T.map₂ ((𝟙 j) ×ₘ ψ.inv) ≫ T.map₂ (φ.hom ×ₘ ψ.hom) ≫
      (T.mapId (p, a)).hom) ≫ (ρ_ _).hom = T.map₂ ((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ 𝟙 (𝟙 a))
  have h₁ : (((𝟙 j) ×ₘ ψ.inv) ≫ (φ.hom ×ₘ ψ.hom) : (j ×ₘ 𝟙 a) ⟶ (𝟙 p ×ₘ 𝟙 a)) =
      (φ.hom ×ₘ 𝟙 (𝟙 a)) := Prod.ext (Category.id_comp _) ψ.inv_hom_id
  have h₂ : ((i ◁ φ.hom ≫ (ρ_ i).hom) ×ₘ 𝟙 (𝟙 a) : ((i ≫ j) ×ₘ 𝟙 a) ⟶ (i ×ₘ 𝟙 a)) =
      ((𝟙 (i ≫ j)) ×ₘ (λ_ (𝟙 a)).inv) ≫ ((i ×ₘ 𝟙 a) ◁ ((φ.hom ×ₘ 𝟙 (𝟙 a)) : (j ×ₘ 𝟙 a) ⟶
        (𝟙 p ×ₘ 𝟙 a)) ≫
        (ρ_ (i ×ₘ 𝟙 a)).hom) := by
    refine Prod.ext (Category.id_comp _).symm ?_
    change 𝟙 (𝟙 a) = (λ_ (𝟙 a)).inv ≫ 𝟙 a ◁ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).hom
    simp
  simp only [Category.assoc]
  rw [← T.map₂_comp_assoc]
  erw [h₁, h₂, T.map₂_comp, T.map₂_comp, Pseudofunctor.map₂_whisker_left, T.map₂_right_unitor]
  simp only [Category.assoc, whiskerLeft_comp]
  erw [Iso.inv_hom_id_assoc]

/-- Merging `1 ⊗ i` with a tensor of two endomorphisms isomorphic to identities amounts to
collapsing that tensor by the unit constraint. -/
theorem tensorator_merge_right {B : Type u₂} [Bicategory.{w₂, v₂} B] (T : B × B ⥤ᵖ B) {z p a : B}
    (i : z ⟶ p) {j : p ⟶ p} {k : a ⟶ a} (φ : k ≅ 𝟙 a) (ψ : j ≅ 𝟙 p) :
    (whiskerLeftIso (T.map (𝟙 a ×ₘ i))
        (T.map₂Iso (Iso.prod φ (Iso.refl j) : (k ×ₘ j) ≅ (𝟙 a ×ₘ j))) ≪≫
      tensorator T (𝟙 a) (𝟙 a) i j ≪≫
      T.map₂Iso (Iso.prod (λ_ (𝟙 a)) (Iso.refl (i ≫ j)) :
        ((𝟙 a ≫ 𝟙 a) ×ₘ (i ≫ j)) ≅ (𝟙 a ×ₘ (i ≫ j)))).hom ≫
      (T.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (whiskerLeftIso i ψ ≪≫ ρ_ i) :
        (𝟙 a ×ₘ (i ≫ j)) ≅ (𝟙 a ×ₘ i))).hom =
    T.map (𝟙 a ×ₘ i) ◁ (T.map₂ (φ.hom ×ₘ ψ.hom) ≫ (T.mapId (a, p)).hom) ≫ (ρ_ _).hom := by
  change (T.map (𝟙 a ×ₘ i) ◁ T.map₂ (φ.hom ×ₘ 𝟙 j) ≫ (T.mapComp (𝟙 a ×ₘ i) (𝟙 a ×ₘ j)).inv ≫
    T.map₂ ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (i ≫ j))) ≫
    T.map₂ ((𝟙 (𝟙 a)) ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom)) = _
  have h : (((λ_ (𝟙 a)).hom ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom)) :
      ((𝟙 a ≫ 𝟙 a) ×ₘ (i ≫ j)) ⟶ (𝟙 a ×ₘ i)) =
      (𝟙 a ×ₘ i) ◁ ((𝟙 (𝟙 a)) ×ₘ ψ.hom) ≫ (ρ_ (𝟙 a ×ₘ i)).hom := by
    refine Prod.ext ?_ rfl
    change (λ_ (𝟙 a)).hom = 𝟙 a ◁ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).hom
    simp [unitors_equal]
  have h' : ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (i ≫ j)) ≫
      ((𝟙 (𝟙 a)) ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom)) =
      (((λ_ (𝟙 a)).hom ×ₘ (i ◁ ψ.hom ≫ (ρ_ i).hom)) :
      ((𝟙 a ≫ 𝟙 a) ×ₘ (i ≫ j)) ⟶ (𝟙 a ×ₘ i)) :=
    Prod.ext (Category.comp_id _) (Category.id_comp _)
  have h'' : ((φ.hom ×ₘ 𝟙 j) ≫ ((𝟙 (𝟙 a)) ×ₘ ψ.hom) : (k ×ₘ j) ⟶ (𝟙 a ×ₘ 𝟙 p)) =
      (φ.hom ×ₘ ψ.hom) :=
    Prod.ext (Category.comp_id _) (Category.id_comp _)
  rw [Category.assoc, Category.assoc, ← T.map₂_comp]
  erw [h', h, T.map₂_comp, Pseudofunctor.map₂_whisker_left, T.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← T.map₂_comp]
  rw [whiskerLeft_comp, Category.assoc]
  erw [h'']

end FurtherTheory.CompositeWithIdentity
