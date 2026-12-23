/-
The pseudocolimit of categories is a bicolimit.
-/
import Canon.Lemmas.Links2.PseudoColimit.Total
import Canon.Published2.Bicolimit

/-!
# The pseudocolimit of categories is a bicolimit

A functor from the total category of a diagram of categories that inverts the cocartesian morphisms
is the same as a cocone of the diagram in the bicategory of categories.  So the localization at
these morphisms is a bicolimit of the diagram.

## Main definitions

* `Published2.PseudoColimit.ofFunctor T hT`: the cocone given by a functor from the total category.
* `Published2.PseudoColimit.cocone F`: the cocone of the pseudocolimit.

## Main results

* `Published2.PseudoColimit.isBicolimit_cocone`: this cocone is a bicolimit.
-/

namespace Published2.PseudoColimit

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.Grothendieck
open scoped Pseudofunctor.StrongTrans

universe w

variable {𝒮 : Type w} [Category.{w} 𝒮] {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, w}}

section Functor

variable {E : Type w} [Category.{w} E] (T : ∫ F ⥤ E)
  (hT : (cocartesian (forget F)).IsInvertedBy T)

/-- The comparison of the values of a functor on the objects and on their images. -/
noncomputable def comparison {s t : 𝒮} (f : s ⟶ t) :
    (F.map f.toLoc).toFunctor ⋙ inclusion F t ⋙ T ≅ inclusion F s ⋙ T :=
  (NatIso.ofComponents (F := inclusion F s ⋙ T)
    (G := (F.map f.toLoc).toFunctor ⋙ inclusion F t ⋙ T)
    (fun x => @asIso _ _ _ _ (T.map (lift f x)) (hT _ (cocartesian_lift f x))) fun k => by
      change T.map (vertical s k) ≫ T.map (lift f _) = T.map (lift f _) ≫ T.map (vertical t _)
      rw [← T.map_comp, ← T.map_comp, vertical_comp_lift]).symm

/-- The component of the comparison at an object. -/
noncomputable def back {s t : 𝒮} (f : s ⟶ t) (x : F.obj ⟨s⟩) :
    T.obj ⟨t, (F.map f.toLoc).toFunctor.obj x⟩ ⟶ T.obj ⟨s, x⟩ :=
  (comparison T hT f).hom.app x

/-- It is inverse to the value at the morphism `lift f x`. -/
theorem back_eq_iff {s t : 𝒮} (f : s ⟶ t) (x : F.obj ⟨s⟩)
    (c : T.obj ⟨t, (F.map f.toLoc).toFunctor.obj x⟩ ⟶ T.obj ⟨s, x⟩) :
    back T hT f x = c ↔ T.map (lift f x) ≫ c = 𝟙 _ := by
  have h : T.map (lift f x) ≫ back T hT f x = 𝟙 _ := (comparison T hT f).inv_hom_id_app x
  have := hT _ (cocartesian_lift f x)
  rw [← h, cancel_epi, eq_comm]

/-- The comparison of an identity. -/
theorem back_id (s : 𝒮) (x : F.obj ⟨s⟩) :
    back T hT (𝟙 s) x = T.map (vertical s ((F.mapId ⟨s⟩).hom.toNatTrans.app x)) :=
  (back_eq_iff T hT (𝟙 s) x _).2 ((T.map_comp _ _).symm.trans
    ((congrArg T.map (lift_id s x)).trans (T.map_id _)))

/-- The comparison of a composite. -/
theorem back_comp {s t u : 𝒮} (f : s ⟶ t) (g : t ⟶ u) (x : F.obj ⟨s⟩) :
    back T hT (f ≫ g) x =
      T.map (vertical u ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x)) ≫
        back T hT g ((F.map f.toLoc).toFunctor.obj x) ≫ back T hT f x := by
  have h {X₀ X₁ X₂ X₃ : E} {p : X₀ ⟶ X₃} {v : X₃ ⟶ X₂} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₁}
      {d : X₁ ⟶ X₀} (h : p ≫ v = a ≫ b) (hb : b ≫ c = 𝟙 _) (ha : a ≫ d = 𝟙 _) :
      p ≫ v ≫ c ≫ d = 𝟙 _ := by
    rw [reassoc_of% h, reassoc_of% hb, ha]
  exact (back_eq_iff T hT (f ≫ g) x _).2 (h ((T.map_comp _ _).symm.trans
    ((congrArg T.map (lift_comp f g x)).trans (T.map_comp _ _))) ((back_eq_iff T hT g _ _).1 rfl)
    ((back_eq_iff T hT f x _).1 rfl))

/-- The cocone given by a functor from the total category that inverts the cocartesian morphisms. -/
noncomputable def ofFunctor : F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) (Cat.of E) where
  app s := (inclusion F s.as ⋙ T).toCatHom
  naturality f := Cat.Hom.isoMk (comparison T hT f.as)
  naturality_naturality {s t f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    ext x
    change T.map ((inclusion F t.as).map ((F.map₂ (𝟙 f)).toNatTrans.app x)) ≫
      back T hT f.as x = back T hT f.as x ≫ 𝟙 _
    rw [F.map₂_id, Cat.Hom₂.id_app, Functor.map_id, Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id s := by
    ext x
    have h {X Y : E} {a b : X ⟶ Y} (h : a = b) : a ≫ 𝟙 Y = b ≫ 𝟙 Y ≫ 𝟙 Y := by simp [h]
    exact h (back_id T hT s.as x)
  naturality_comp {s t u} f g := by
    ext x
    have h {X₁ X₂ X₃ X₄ : E} {a : X₁ ⟶ X₄} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄}
      (h : a = b ≫ c ≫ d) : a ≫ 𝟙 X₄ = b ≫ 𝟙 X₂ ≫ c ≫ 𝟙 X₃ ≫ d ≫ 𝟙 X₄ := by simp [h]
    exact h (back_comp T hT f.as g.as x)

end Functor

variable (F) in
/-- The functor from the total category to the pseudocolimit. -/
abbrev quotient : ∫ F ⥤ PseudoColimit F :=
  (cocartesian (forget F)).Q

variable (F) in
/-- The cocone of the pseudocolimit. -/
noncomputable def cocone :
    F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) (Cat.of (PseudoColimit F)) :=
  ofFunctor (quotient F) (cocartesian (forget F)).Q_inverts

variable {E : Cat.{w, w}}

/-- The component at a morphism of the composite of the cocone and a functor. -/
theorem cocone_comp_naturality (f : Cat.of (PseudoColimit F) ⟶ E) {s t : 𝒮} (u : s ⟶ t)
    (x : F.obj ⟨s⟩) :
    ((cocone F ≫ (Bicolimit.constantMap (LocallyDiscrete 𝒮) _ E).obj f).naturality
      u.toLoc).hom.toNatTrans.app x =
      f.toFunctor.map (back (quotient F) (cocartesian (forget F)).Q_inverts u x) := by
  have h {X Y : E} (a : X ⟶ Y) : 𝟙 X ≫ a ≫ 𝟙 Y ≫ (𝟙 Y ≫ 𝟙 Y) ≫ 𝟙 Y = a := by simp
  exact h _

/-- A modification between cocones given by functors from the pseudocolimit comes from a natural
transformation of the functors. -/
theorem exists_natTrans {f g : Cat.of (PseudoColimit F) ⟶ E}
    (Γ : cocone F ≫ (Bicolimit.constantMap (LocallyDiscrete 𝒮) _ E).obj f ⟶
      cocone F ≫ (Bicolimit.constantMap (LocallyDiscrete 𝒮) _ E).obj g) :
    ∃ η : f ⟶ g, ∀ a : ∫ F, η.toNatTrans.app ((quotient F).obj a) =
      (Γ.as.app ⟨a.base⟩).toNatTrans.app a.fiber := by
  let Q := quotient F
  have hQ := (cocartesian (forget F)).Q_inverts
  let γ (a : ∫ F) : f.toFunctor.obj (Q.obj a) ⟶ g.toFunctor.obj (Q.obj a) :=
    (Γ.as.app ⟨a.base⟩).toNatTrans.app a.fiber
  have h1 {s t : 𝒮} (u : s ⟶ t) (x : F.obj ⟨s⟩) :
      γ ⟨t, (F.map u.toLoc).toFunctor.obj x⟩ ≫ g.toFunctor.map (back Q hQ u x) =
        f.toFunctor.map (back Q hQ u x) ≫ γ ⟨s, x⟩ := by
    rw [← cocone_comp_naturality, ← cocone_comp_naturality]
    exact congrArg (fun η => η.toNatTrans.app x) (Γ.as.naturality u.toLoc)
  have h2 {s t : 𝒮} (u : s ⟶ t) (x : F.obj ⟨s⟩) :
      f.toFunctor.map (Q.map (lift u x)) ≫ γ ⟨t, (F.map u.toLoc).toFunctor.obj x⟩ =
        γ ⟨s, x⟩ ≫ g.toFunctor.map (Q.map (lift u x)) := by
    have h {X Y X' Y' : E} {l : X ⟶ Y} {b : Y ⟶ X} {l' : X' ⟶ Y'} {b' : Y' ⟶ X'} {p : X ⟶ X'}
        {q : Y ⟶ Y'} (h : q ≫ b' = b ≫ p) (hl : l ≫ b = 𝟙 X) (hl' : b' ≫ l' = 𝟙 Y') :
        l ≫ q = p ≫ l' := by
      rw [← Category.comp_id q, ← hl', reassoc_of% h, reassoc_of% hl]
    refine h (h1 u x) ?_ ?_
    · exact (f.toFunctor.map_comp _ _).symm.trans ((congrArg f.toFunctor.map
        ((back_eq_iff Q hQ u x _).1 rfl)).trans (f.toFunctor.map_id _))
    · exact (g.toFunctor.map_comp _ _).symm.trans ((congrArg g.toFunctor.map
        ((comparison Q hQ u).hom_inv_id_app x)).trans (g.toFunctor.map_id _))
  have h3 {a b : ∫ F} (φ : a ⟶ b) (d : Cat.of (PseudoColimit F) ⟶ E) : d.toFunctor.map (Q.map φ) =
      d.toFunctor.map (Q.map (lift φ.base a.fiber)) ≫
        d.toFunctor.map (Q.map (vertical b.base φ.fiber)) :=
    (congrArg (fun ψ => d.toFunctor.map (Q.map ψ)) (lift_comp_vertical φ).symm).trans
      ((congrArg d.toFunctor.map (Q.map_comp _ _)).trans (d.toFunctor.map_comp _ _))
  let τ : Q ⋙ f.toFunctor ⟶ Q ⋙ g.toFunctor :=
    { app := γ
      naturality a b φ := by
        have h {X Y Z X' Y' Z' : E} {l : X ⟶ Y} {k : Y ⟶ Z} {l' : X' ⟶ Y'} {k' : Y' ⟶ Z'}
            {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'} (hl : l ≫ q = p ≫ l') (hk : k ≫ r = q ≫ k') :
            (l ≫ k) ≫ r = p ≫ l' ≫ k' := by
          rw [Category.assoc, hk, reassoc_of% hl]
        exact (congrArg (· ≫ γ b) (h3 φ f)).trans ((h (h2 φ.base a.fiber)
          ((Γ.as.app ⟨b.base⟩).toNatTrans.naturality φ.fiber)).trans
          (congrArg (γ a ≫ ·) (h3 φ g)).symm) }
  exact ⟨⟨Localization.Construction.natTransExtension τ⟩,
    Localization.Construction.NatTransExtension.app_eq τ⟩

/-- The functor from the total category given by a cocone. -/
def toFunctor (τ : F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) E) : ∫ F ⥤ E :=
  Pseudofunctor.Grothendieck.map τ ⋙
    { obj a := a.fiber
      map φ := φ.fiber
      map_id _ := rfl
      map_comp _ _ := Category.id_comp _ }

/-- It inverts the cocartesian morphisms. -/
theorem toFunctor_inverts (τ : F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) E) :
    (cocartesian (forget F)).IsInvertedBy (toFunctor τ) := by
  intro a b φ hφ
  have h {X Y Z : E} {p : X ⟶ Y} {q : Y ⟶ Z} (hp : IsIso p) (hq : IsIso q) : IsIso (p ≫ q) :=
    inferInstance
  exact h (p := (τ.naturality φ.base.toLoc).inv.toNatTrans.app a.fiber)
    (q := (τ.app ⟨b.base⟩).toFunctor.map φ.fiber)
    ((Cat.Hom.toNatIso (τ.naturality φ.base.toLoc)).symm.app a.fiber).isIso_hom
    (@Functor.map_isIso _ _ _ _ _ _ (τ.app ⟨b.base⟩).toFunctor φ.fiber ((cocartesian_iff φ).1 hφ))

/-- On the category over `s` it is the component of the cocone. -/
theorem toFunctor_map_vertical (τ : F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) E) {s : 𝒮}
    {x y : F.obj ⟨s⟩} (k : x ⟶ y) :
    (toFunctor τ).map (vertical s k) = (τ.app ⟨s⟩).toFunctor.map k := by
  have h1 {X Y : E} {a b : X ⟶ Y} (h : a ≫ 𝟙 Y = b ≫ 𝟙 Y ≫ 𝟙 Y) : a = b := by simpa using h
  have h2 {X Y Z : E} {i : X ⟶ Y} {j m : Y ⟶ X} {l : X ⟶ Z} {n : Y ⟶ Z} (hi : i ≫ j = 𝟙 X)
      (hm : j = m) (hn : n = m ≫ l) : i ≫ n = l := by
    rw [hn, ← hm, reassoc_of% hi]
  exact h2 ((Cat.Hom.toNatIso (τ.naturality (𝟙 ⟨s⟩))).inv_hom_id_app x)
    (h1 (congrArg (fun η => η.toNatTrans.app x) (τ.naturality_id ⟨s⟩)))
    ((τ.app ⟨s⟩).toFunctor.map_comp _ _)

/-- Every cocone is given by a functor from the pseudocolimit. -/
theorem exists_comp_iso (τ : F ⟶ Bicolimit.constant (LocallyDiscrete 𝒮) E) :
    ∃ f : Cat.of (PseudoColimit F) ⟶ E,
      Nonempty (cocone F ≫ (Bicolimit.constantMap (LocallyDiscrete 𝒮) _ E).obj f ≅ τ) := by
  let T := toFunctor τ
  have hT := toFunctor_inverts τ
  let L := Localization.Construction.lift T hT
  have hL {a b : ∫ F} (φ : a ⟶ b) : L.map ((quotient F).map φ) = T.map φ :=
    (Functor.congr_hom (Localization.Construction.fac T hT) φ).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨L.toCatHom, ⟨StrongTrans.isoMk
    (fun s => Cat.Hom.isoMk (F := (inclusion F s.as ⋙ quotient F) ⋙ L) (G := (τ.app s).toFunctor)
      (NatIso.ofComponents (fun x => Iso.refl _) fun k => ?_)) fun {s t} u => ?_⟩⟩
  · exact (Category.comp_id _).trans
      (((hL _).trans (toFunctor_map_vertical τ k)).trans (Category.id_comp _).symm)
  · ext x
    have h {X Y : E} {a b : X ⟶ Y} {c d : Y ⟶ X} (hc : a ≫ c = 𝟙 X) (hab : a = b)
        (hd : d ≫ b = 𝟙 Y) : 𝟙 Y ≫ d = c ≫ 𝟙 X := by
      rw [Category.id_comp, Category.comp_id, ← Category.comp_id d, ← hc, hab, reassoc_of% hd]
    refine h (a := L.map ((quotient F).map (lift u.as x)))
      (b := (τ.naturality u).inv.toNatTrans.app x) ?_ ?_
      ((Cat.Hom.toNatIso (τ.naturality u)).hom_inv_id_app x)
    · exact (congrArg (L.map ((quotient F).map (lift u.as x)) ≫ ·)
        (cocone_comp_naturality L.toCatHom u.as x)).trans ((L.map_comp _ _).symm.trans
        ((congrArg L.map ((back_eq_iff _ (cocartesian (forget F)).Q_inverts u.as x _).1 rfl)).trans
        (L.map_id _)))
    · exact (hL _).trans ((congrArg ((τ.naturality u).inv.toNatTrans.app x ≫ ·)
        ((τ.app t).toFunctor.map_id _)).trans (Category.comp_id _))

variable (F) in
/-- The pseudocolimit of a diagram of categories is its bicolimit in the bicategory of categories.
-/
theorem isBicolimit_cocone : Bicolimit.IsBicolimit (cocone F) := fun E =>
  { faithful := ⟨fun {f g η η'} h => by
      ext y
      obtain ⟨⟨s, x⟩, rfl⟩ :=
        (Localization.Construction.objEquiv (cocartesian (forget F))).surjective y
      exact congrArg (fun Γ => (Γ.as.app ⟨s⟩).toNatTrans.app x) h⟩
    full := ⟨fun {f g} Γ => by
      obtain ⟨η, hη⟩ := exists_natTrans Γ
      refine ⟨η, ?_⟩
      ext s x
      exact hη ⟨s.as, x⟩⟩
    essSurj := ⟨exists_comp_iso⟩ }

end Published2.PseudoColimit
