import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# Identifications of functors to Drinfeld centres

## Main definitions

* `FurtherNotions.MugerFibre.CentralIso F F' f g`: identifications, along `f` and `g`, of functors `F`
  and `F'` to Drinfeld centres.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.MugerFibre

section

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C] {A' : Type u₃} [Category.{v₃} A'] [MonoidalCategory A'] {C' : Type u₄}
  [Category.{v₄} C'] [MonoidalCategory C'] {A'' : Type u₅} [Category.{v₅} A'']
  [MonoidalCategory A''] {C'' : Type u₆} [Category.{v₆} C''] [MonoidalCategory C'']

/-- An identification, along `f : A ⥤ A'` and `g : C ⥤ C'`, of a functor from `A` to the Drinfeld
centre of `C` with one from `A'` to that of `C'`: a monoidal isomorphism that carries half-braidings
to half-braidings. -/
structure CentralIso (F : A ⥤ DrinfeldCenter C) [F.Monoidal] (F' : A' ⥤ DrinfeldCenter C')
    [F'.Monoidal] (f : A ⥤ A') [f.Monoidal] (g : C ⥤ C') [g.Monoidal] where
  /-- The isomorphism. -/
  iso : (F ⋙ DrinfeldCenter.forget C) ⋙ g ≅ f ⋙ F' ⋙ DrinfeldCenter.forget C'
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom
  /-- It carries half-braidings to half-braidings. -/
  halfBraiding (a : A) (X : C) :
    μ g _ X ≫ g.map (DrinfeldCenter.halfBraiding (F.obj a) X).hom ≫ δ g X _ ≫
        g.obj X ◁ iso.hom.app a =
      iso.hom.app a ▷ g.obj X ≫ (DrinfeldCenter.halfBraiding (F'.obj (f.obj a)) (g.obj X)).hom

namespace CentralIso

/-- The identification of a functor with itself. -/
def refl (F : A ⥤ DrinfeldCenter C) [F.Monoidal] : CentralIso F F (𝟭 A) (𝟭 C) where
  iso := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  isMonoidal := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  halfBraiding a X := by
    simp

variable {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {F' : A' ⥤ DrinfeldCenter C'} [F'.Monoidal]
  {F'' : A'' ⥤ DrinfeldCenter C''} [F''.Monoidal] {f : A ⥤ A'} [f.Monoidal] {g : C ⥤ C'}
  [g.Monoidal] {f' : A' ⥤ A''} [f'.Monoidal] {g' : C' ⥤ C''} [g'.Monoidal]

/-- Identifications with the same components are equal. -/
theorem ext' {α β : CentralIso F F' f g} (h : ∀ a, α.iso.hom.app a = β.iso.hom.app a) :
    α = β := by
  obtain ⟨i, _, _⟩ := α
  obtain ⟨i', _, _⟩ := β
  obtain rfl : i = i' := Iso.ext (NatTrans.ext (funext h))
  rfl

/-- Identifications compose. -/
def trans (α : CentralIso F F' f g) (β : CentralIso F' F'' f' g') :
    CentralIso F F'' (f ⋙ f') (g ⋙ g') where
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α.iso g' ≪≫
    Functor.associator f _ _ ≪≫ Functor.isoWhiskerLeft f β.iso ≪≫ (Functor.associator _ _ _).symm
  isMonoidal := by
    have := α.isMonoidal
    have := β.isMonoidal
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  halfBraiding a X := by
    have h := congrArg g'.map (α.halfBraiding a X)
    simp only [Functor.map_comp] at h
    simp [reassoc_of% h, ← β.halfBraiding, ← μ_natural_left_assoc]

@[simp]
theorem refl_app (a : A) : (refl F).iso.hom.app a = 𝟙 _ := by
  simp [refl]

@[simp]
theorem trans_app (α : CentralIso F F' f g) (β : CentralIso F' F'' f' g') (a : A) :
    (α.trans β).iso.hom.app a = g'.map (α.iso.hom.app a) ≫ β.iso.hom.app (f.obj a) := by
  simp [trans]

theorem refl_trans_app (α : CentralIso F F' f g) (a : A) :
    ((refl F).trans α).iso.hom.app a = α.iso.hom.app a := by
  simp

theorem trans_refl_app (α : CentralIso F F' f g) (a : A) :
    (α.trans (refl F')).iso.hom.app a = α.iso.hom.app a := by
  simp

theorem trans_assoc_app {A₀ : Type*} [Category A₀] [MonoidalCategory A₀] {C₀ : Type*} [Category C₀]
    [MonoidalCategory C₀] {F₀ : A₀ ⥤ DrinfeldCenter C₀} [F₀.Monoidal] {f₀ : A'' ⥤ A₀}
    [f₀.Monoidal] {g₀ : C'' ⥤ C₀} [g₀.Monoidal] (α : CentralIso F F' f g)
    (β : CentralIso F' F'' f' g') (γ : CentralIso F'' F₀ f₀ g₀) (a : A) :
    ((α.trans β).trans γ).iso.hom.app a = (α.trans (β.trans γ)).iso.hom.app a := by
  simp

end CentralIso

end

/-! ### Isomorphic functors -/

namespace CentralIso

section

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C] {A' : Type u₃} [Category.{v₃} A'] [MonoidalCategory A'] {C' : Type u₄}
  [Category.{v₄} C'] [MonoidalCategory C'] {A₁ : Type u₅} [Category.{v₅} A₁] [MonoidalCategory A₁]
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {F' : A' ⥤ DrinfeldCenter C'} [F'.Monoidal]
  {f : A ⥤ A'} [f.Monoidal] {g : C ⥤ C'} [g.Monoidal] {F₁ : A₁ ⥤ DrinfeldCenter C} [F₁.Monoidal]
  {u : A₁ ⥤ A} [u.Monoidal] {f₁ : A₁ ⥤ A'} [f₁.Monoidal]

/-- An identification along isomorphic functors. -/
def ofIso (α : CentralIso F F' f g) (e : u ⋙ F ≅ F₁) [NatTrans.IsMonoidal e.hom]
    (e' : u ⋙ f ≅ f₁) [NatTrans.IsMonoidal e'.hom] : CentralIso F₁ F' f₁ g where
  iso := Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm (DrinfeldCenter.forget C) ≪≫
      Functor.associator u F _) g ≪≫ Functor.associator u _ g ≪≫
    Functor.isoWhiskerLeft u α.iso ≪≫ (Functor.associator u f _).symm ≪≫
      Functor.isoWhiskerRight e' (F' ⋙ DrinfeldCenter.forget C')
  isMonoidal := by
    have := α.isMonoidal
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  halfBraiding a X := by
    have h := α.halfBraiding (u.obj a) X
    have h₁ := congrArg g.map (DrinfeldCenter.halfBraiding_comm (e.inv.app a) X)
    have h₂ := DrinfeldCenter.halfBraiding_comm (F'.map (e'.hom.app a)) (g.obj X)
    simp only [Functor.map_comp, Functor.comp_obj] at h₁ h₂
    simp [← reassoc_of% h₁, ← μ_natural_left_assoc, reassoc_of% h, h₂]

theorem ofIso_app (α : CentralIso F F' f g) (e : u ⋙ F ≅ F₁) [NatTrans.IsMonoidal e.hom]
    (e' : u ⋙ f ≅ f₁) [NatTrans.IsMonoidal e'.hom] (a : A₁) : (α.ofIso e e').iso.hom.app a =
      g.map ((DrinfeldCenter.forget C).map (e.inv.app a)) ≫ α.iso.hom.app (u.obj a) ≫
        (DrinfeldCenter.forget C').map (F'.map (e'.hom.app a)) := by
  simp [ofIso]

end

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C] {A' : Type u₃} [Category.{v₃} A'] [MonoidalCategory A'] {C' : Type u₄}
  [Category.{v₄} C'] [MonoidalCategory C'] {C'' : Type u₅} [Category.{v₅} C'']
  [MonoidalCategory C'']
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {F' : A ⥤ DrinfeldCenter C'} [F'.Monoidal]
  {F'' : A' ⥤ DrinfeldCenter C''} [F''.Monoidal] {f : A ⥤ A'} [f.Monoidal] {g g' : C ⥤ C''}
  [g.Monoidal] [g'.Monoidal] {e : C ⥤ C'} [e.Monoidal] {h : C' ⥤ C''} [h.Monoidal]

/-- An isomorphism of functors to the Drinfeld centre is an identification. -/
def ofNatIso {F₁ : A' ⥤ DrinfeldCenter C} [F₁.Monoidal] (θ : F ≅ f ⋙ F₁)
    [NatTrans.IsMonoidal θ.hom] : CentralIso F F₁ f (𝟭 C) where
  iso := Functor.rightUnitor _ ≪≫ Functor.isoWhiskerRight θ (DrinfeldCenter.forget C) ≪≫
    Functor.associator _ _ _
  isMonoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  halfBraiding a X := by
    have h := DrinfeldCenter.halfBraiding_comm (θ.hom.app a) X
    simpa using h.symm

theorem ofNatIso_app {F₁ : A' ⥤ DrinfeldCenter C} [F₁.Monoidal] (θ : F ≅ f ⋙ F₁)
    [NatTrans.IsMonoidal θ.hom] (a : A) :
    (ofNatIso θ).iso.hom.app a = (DrinfeldCenter.forget C).map (θ.hom.app a) := by
  simp [ofNatIso]

/-- An identification along an isomorphic functor. -/
def ofTargetIso (α : CentralIso F F'' f g) (θ : g' ≅ g) [NatTrans.IsMonoidal θ.hom] :
    CentralIso F F'' f g' where
  iso := Functor.isoWhiskerLeft _ θ ≪≫ α.iso
  isMonoidal := by
    have := α.isMonoidal
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  halfBraiding a X := by
    have h₁ := NatTrans.IsMonoidal.tensor (τ := θ.hom) ((DrinfeldCenter.forget C).obj (F.obj a)) X
    have h₂ := NatTrans.IsMonoidal.tensor (τ := θ.hom) X ((DrinfeldCenter.forget C).obj (F.obj a))
    have h₃ := α.halfBraiding a X
    have h₄ : δ g' X ((DrinfeldCenter.forget C).obj (F.obj a)) ≫
        (θ.hom.app X ⊗ₘ θ.hom.app ((DrinfeldCenter.forget C).obj (F.obj a))) =
          θ.hom.app _ ≫ δ g X ((DrinfeldCenter.forget C).obj (F.obj a)) := by
      rw [← cancel_epi (μ g' X _), Functor.Monoidal.μ_δ_assoc, reassoc_of% h₂,
        Functor.Monoidal.μ_δ, Category.comp_id]
    have h₅ := θ.hom.naturality (DrinfeldCenter.halfBraiding (F.obj a) X).hom
    have h₆ := DrinfeldCenter.halfBraiding_naturality (F''.obj (f.obj a)) (θ.hom.app X)
    rw [← cancel_mono (θ.hom.app X ▷ _)]
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      Functor.comp_obj]
    rw [← h₆, whisker_exchange, ← tensorHom_def'_assoc, reassoc_of% h₄, reassoc_of% h₅,
      reassoc_of% h₁, h₃, ← whisker_exchange_assoc, tensorHom_def_assoc]

theorem ofTargetIso_app (α : CentralIso F F'' f g) (θ : g' ≅ g) [NatTrans.IsMonoidal θ.hom]
    (a : A) : (α.ofTargetIso θ).iso.hom.app a = θ.hom.app _ ≫ α.iso.hom.app a := by
  simp [ofTargetIso]

/-- An identification may be divided by one along an essentially surjective functor. -/
def desc [e.EssSurj] (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F F'' f (e ⋙ h)) :
    CentralIso F' F'' f h where
  iso := (Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h).symm ≪≫
    Functor.associator _ e h ≪≫ α.iso
  isMonoidal := by
    have := α.isMonoidal
    have := β.isMonoidal
    have : NatTrans.IsMonoidal (Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h).hom := by
      simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
      infer_instance
    have : NatTrans.IsMonoidal (Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h).inv :=
      inferInstance
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  halfBraiding a X := by
    have key (X : C) : μ h ((DrinfeldCenter.forget C').obj (F'.obj a)) (e.obj X) ≫
        h.map (DrinfeldCenter.halfBraiding (F'.obj a) (e.obj X)).hom ≫ δ h (e.obj X) _ =
          h.map (β.iso.inv.app a) ▷ _ ≫ μ (e ⋙ h) _ X ≫
            (e ⋙ h).map (DrinfeldCenter.halfBraiding (F.obj a) X).hom ≫ δ (e ⋙ h) X _ ≫
              _ ◁ h.map (β.iso.hom.app a) := by
      have h₁ := congrArg h.map (β.halfBraiding a X)
      simp only [Functor.map_comp] at h₁
      have h₂ : h.map (β.iso.inv.app a ▷ e.obj X) ≫ h.map (β.iso.hom.app a ▷ e.obj X) = 𝟙 _ := by
        rw [← Functor.map_comp, ← comp_whiskerRight, Iso.inv_hom_id_app]
        simp
      simp [reassoc_of% h₁, reassoc_of% h₂]
    have main (X : C) : μ h ((DrinfeldCenter.forget C').obj (F'.obj a)) (e.obj X) ≫
        h.map (DrinfeldCenter.halfBraiding (F'.obj a) (e.obj X)).hom ≫ δ h (e.obj X) _ ≫
          _ ◁ (h.map (β.iso.inv.app a) ≫ α.iso.hom.app a) =
            (h.map (β.iso.inv.app a) ≫ α.iso.hom.app a) ▷ _ ≫
              (DrinfeldCenter.halfBraiding (F''.obj (f.obj a)) _).hom := by
      have h₂ : h.map (β.iso.hom.app a) ≫ h.map (β.iso.inv.app a) ≫ α.iso.hom.app a =
          α.iso.hom.app a := by
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
        simp
      rw [reassoc_of% key X, ← whiskerLeft_comp, h₂]
      refine (congrArg (_ ≫ ·) (α.halfBraiding a X)).trans ?_
      rw [comp_whiskerRight, Category.assoc]
      rfl
    let u := e.objObjPreimageIso X
    have h₃ := congrArg h.map (DrinfeldCenter.halfBraiding_naturality (F'.obj a) u.hom)
    have h₄ := DrinfeldCenter.halfBraiding_naturality (F''.obj (f.obj a)) (h.map u.hom)
    have h₅ := main (e.objPreimage X)
    let γ := h.map (β.iso.inv.app a) ≫ α.iso.hom.app a
    have hγ : ((Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h).symm ≪≫
        Functor.associator _ e h ≪≫ α.iso).hom.app a = γ := by
      simp [γ]
    rw [← cancel_epi (_ ◁ h.map u.hom), hγ]
    simp only [Functor.map_comp] at h₃
    rw [μ_natural_right_assoc, reassoc_of% h₃, ← δ_natural_left_assoc, ← whisker_exchange,
      whisker_exchange_assoc]
    refine Eq.trans ?_ ((congrArg (· ≫ _) h₅).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) h₄.symm)))
    simp only [Category.assoc]
    rfl

theorem desc_app [e.EssSurj] (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F F'' f (e ⋙ h))
    (a : A) : (desc β α).iso.hom.app a = h.map (β.iso.inv.app a) ≫ α.iso.hom.app a := by
  simp [desc]

/-- The quotient of two identifications that agree consists of identities. -/
theorem desc_ofTargetIso_app [e.EssSurj] (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F F'' f g)
    (θ : e ⋙ h ≅ g) [NatTrans.IsMonoidal θ.hom] (hθ : ∀ c, ∃ p, θ.hom.app c = eqToHom p) {a : A}
    (hβ : ∃ p q, h.map (β.iso.hom.app a) = eqToHom p ≫ α.iso.hom.app a ≫ eqToHom q) :
    ∃ p, (desc β (α.ofTargetIso θ)).iso.hom.app a = eqToHom p := by
  obtain ⟨p, q, hβ⟩ := hβ
  obtain ⟨r, hr⟩ := hθ ((F ⋙ DrinfeldCenter.forget C).obj a)
  refine ⟨q.symm, ?_⟩
  rw [desc_app, ofTargetIso_app, ← cancel_epi (h.map (β.iso.hom.app a)), ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, hβ, hr]
  simp

/-- An identification may be composed with one along a functor. -/
def comp (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F' F'' f h) :
    CentralIso F F'' f (e ⋙ h) where
  iso := (Functor.associator _ e h).symm ≪≫
    Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h ≪≫ α.iso
  isMonoidal := by
    have := α.isMonoidal
    have := β.isMonoidal
    have : NatTrans.IsMonoidal (Functor.isoWhiskerRight (β.iso ≪≫ Functor.leftUnitor _) h).hom := by
      simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
      infer_instance
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  halfBraiding a X := by
    have h := congrArg h.map (β.halfBraiding a X)
    simp only [Functor.map_comp] at h
    simp [reassoc_of% h, ← α.halfBraiding, ← μ_natural_left_assoc]

theorem comp_app (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F' F'' f h) (a : A) :
    (comp β α).iso.hom.app a = h.map (β.iso.hom.app a) ≫ α.iso.hom.app a := by
  simp [comp]

/-- Identifications by identities do not change components. -/
theorem comp_trans_app {A₀ : Type*} [Category A₀] [MonoidalCategory A₀] {C₀ : Type*} [Category C₀]
    [MonoidalCategory C₀] {F₀ : A₀ ⥤ DrinfeldCenter C₀} [F₀.Monoidal] {f₀ : A' ⥤ A₀} [f₀.Monoidal]
    {g₀ : C'' ⥤ C₀} [g₀.Monoidal] (β : CentralIso F F' (𝟭 A) e) (α : CentralIso F' F'' f h)
    (γ : CentralIso F'' F₀ f₀ g₀) {a : A} (hα : ∃ p, α.iso.hom.app a = eqToHom p)
    (hγ : ∃ p, γ.iso.hom.app (f.obj a) = eqToHom p) :
    ∃ p, ((β.comp α).trans γ).iso.hom.app a =
      g₀.map (h.map (β.iso.hom.app a)) ≫ eqToHom p := by
  obtain ⟨p, hp⟩ := hα
  obtain ⟨q, hq⟩ := hγ
  refine ⟨(congrArg g₀.obj p).trans q, ?_⟩
  rw [trans_app, comp_app, hp, hq, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]

end CentralIso

end FurtherNotions.MugerFibre
