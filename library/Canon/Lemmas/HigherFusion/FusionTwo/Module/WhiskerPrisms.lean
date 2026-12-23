import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Prisms and natural 2-cells between pasted squares

The equations of a module transformation are equations between pastings of squares. They say
that the cells `ω` and `γ` of the two module 2-functors are natural 2-cells between pasted squares,
which is the form in which they compose.
-/

universe w v u

open CategoryTheory Bicategory SymBicatComp
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]

section Prism

variable {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
  {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
  {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
  {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}

/-- A prism of five squares is a natural 2-cell between two pastings of them. -/
theorem isoNat_of_assocPrism (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω₂ : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (h : e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _) :
    aux2_IsoNat (pasteNat Se.symm N.symm) (pasteNat Sa (pasteNat Sc.symm Sd.symm))
      ω₁.hom ω₂.hom := by
  unfold aux2_IsoNat
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (Se.inv ≫ Se.hom) ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
          a₁ ◁ Sc.inv ▷ d₂ ⊗≫ (a₁ ≫ c₁) ◁ Sd.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.inv ▷ h₂ ⊗≫
          (𝟙 (e₁ ≫ s ≫ h₂) ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
            𝟙 (a₁ ≫ (q ≫ c₂) ≫ d₂)) ⊗≫
          a₁ ◁ Sc.inv ▷ d₂ ⊗≫ (a₁ ≫ c₁) ◁ Sd.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Se.inv ▷ h₂ ⊗≫ e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫
          a₁ ◁ (Sc.hom ≫ Sc.inv) ▷ d₂ ⊗≫ (a₁ ≫ c₁) ◁ Sd.inv ⊗≫ 𝟙 _ := by
      rw [← h]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.inv ▷ h₂ ⊗≫ e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫
          (a₁ ≫ c₁) ◁ (Sd.hom ≫ Sd.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

/-- A natural 2-cell between two pastings of five squares is a prism. -/
theorem assocPrism_of_isoNat (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω₂ : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (h : aux2_IsoNat (pasteNat Se.symm N.symm) (pasteNat Sa (pasteNat Sc.symm Sd.symm))
      ω₁.hom ω₂.hom) :
    e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by
  unfold aux2_IsoNat at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ (Se.hom ≫ Se.inv) ▷ h₂ ⊗≫ e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫
          (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫
          (((α_ _ _ _).inv ≫ Se.inv ▷ h₂ ≫ (α_ _ _ _).hom ≫ e₁ ◁ N.inv ≫ (α_ _ _ _).inv) ≫
            ω₁.hom ▷ t) ⊗≫
          (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ := by bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
          a₁ ◁ Sc.inv ▷ d₂ ⊗≫ (a₁ ≫ c₁) ◁ (Sd.inv ≫ Sd.hom) ⊗≫ a₁ ◁ Sc.hom ▷ d₂ := by
      rw [← h]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
          a₁ ◁ (Sc.inv ≫ Sc.hom) ▷ d₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- A natural 2-cell between a square and a pasting of two is a prism of three squares. -/
theorem unitPrism_of_isoNat {u₁ : P₁ ⟶ T₁} {u₂ : P₂ ⟶ T₂} (γ₁ : u₁ ≅ e₁ ≫ h₁)
    (γ₂ : u₂ ≅ e₂ ≫ h₂) (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Su : p ≫ u₂ ≅ u₁ ≫ t)
    (h : aux2_IsoNat Su (pasteNat Se.symm N.symm) γ₁.hom γ₂.hom) :
    γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ = Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 _ := by
  unfold aux2_IsoNat at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ Su.inv ⊗≫ (Su.hom ≫ γ₁.hom ▷ t) ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ := by
      rw [← cancel_epi Su.hom]
      simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ Se.inv ▷ h₂ ⊗≫ e₁ ◁ (N.inv ≫ N.hom) ⊗≫
          Se.hom ▷ h₂ := by
      rw [← h]
      bicategory
    _ = 𝟙 _ ⊗≫ Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ (Se.inv ≫ Se.hom) ▷ h₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- A prism of three squares is a natural 2-cell between a square and a pasting of two. -/
theorem isoNat_of_unitPrism {u₁ : P₁ ⟶ T₁} {u₂ : P₂ ⟶ T₂} (γ₁ : u₁ ≅ e₁ ≫ h₁)
    (γ₂ : u₂ ≅ e₂ ≫ h₂) (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Su : p ≫ u₂ ≅ u₁ ≫ t)
    (h : γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ = Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 _) :
    aux2_IsoNat Su (pasteNat Se.symm N.symm) γ₁.hom γ₂.hom := by
  unfold aux2_IsoNat
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (Su.hom ≫ Su.inv) ⊗≫ p ◁ γ₂.hom ⊗≫ Se.inv ▷ h₂ ⊗≫ e₁ ◁ N.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ Su.hom ⊗≫ (Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 ((p ≫ e₂) ≫ h₂)) ⊗≫ Se.inv ▷ h₂ ⊗≫ e₁ ◁ N.inv ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Su.hom ⊗≫ γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ (Se.hom ≫ Se.inv) ▷ h₂ ⊗≫
          e₁ ◁ N.inv ⊗≫ 𝟙 _ := by
      rw [← h]
      bicategory
    _ = 𝟙 _ ⊗≫ Su.hom ⊗≫ γ₁.hom ▷ t ⊗≫ e₁ ◁ (N.hom ≫ N.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

end Prism

/-- Natural 2-cells are natural after a change of their common leg. -/
theorem isoNat_changeLeg {a b a' b' : B} {u u₀ : a ⟶ a'} {v : b ⟶ b'} {P Q : a ⟶ b}
    {P' Q' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (l : u₀ ≅ u) (h : aux2_IsoNat n m e e') :
    aux2_IsoNat (whiskerRightIso l P' ≪≫ n) (whiskerRightIso l Q' ≪≫ m) e e' := by
  unfold aux2_IsoNat at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← Category.assoc, whisker_exchange, Category.assoc, h]

/-- A change of the leg of a pasting is a change of the leg of its first square. -/
theorem pasteNat_changeLeg {a b c a' b' c' : B} {u u₀ : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} (l : u₀ ≅ u) (n : u ≫ x' ≅ x ≫ v)
    (q : v ≫ y' ≅ y ≫ w) :
    (whiskerRightIso l (x' ≫ y') ≪≫ pasteNat n q).hom =
      (pasteNat (whiskerRightIso l x' ≪≫ n) q).hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The naturality squares of a strong transformation, read backwards, paste to that of a
composite. -/
theorem isoNat_mapComp_symm {D : Type*} [Bicategory D] {F G : B ⥤ᵖ D} (θ : F ⟶ G) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    aux2_IsoNat (θ.naturality (f ≫ g)).symm
      (pasteNat (θ.naturality f).symm (θ.naturality g).symm) (F.mapComp f g).hom
      (G.mapComp f g).hom := by
  unfold aux2_IsoNat
  rw [← cancel_epi (θ.naturality (f ≫ g)).hom]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [reassoc_of% θ.naturality_comp, Iso.hom_inv_id_assoc]
  simp

/-- The naturality squares of a strong transformation, read backwards, commute with 2-cells. -/
theorem isoNat_map₂_symm {D : Type*} [Bicategory D] {F G : B ⥤ᵖ D} (θ : F ⟶ G) {a b : B}
    {f g : a ⟶ b} (e : f ⟶ g) :
    aux2_IsoNat (θ.naturality f).symm (θ.naturality g).symm (F.map₂ e) (G.map₂ e) := by
  unfold aux2_IsoNat
  simp only [Iso.symm_hom]
  rw [← cancel_mono (θ.naturality g).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, θ.naturality_naturality e, Iso.inv_hom_id_assoc]

end HigherFusion
