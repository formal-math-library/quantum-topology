/-
The 1-morphisms that commute with 2-cells between two transformations, and adjunctions.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ModificationExtension
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Retract

/-!
# Modifications and adjoint 1-morphisms

Let `θ` and `θ'` be transformations between pseudofunctors, with 2-cells `θ_a ⟶ θ'_a` and
`θ_b ⟶ θ'_b`. If a 1-morphism `a ⟶ b` commutes with the 2-cells, so do its retracts and its right
adjoint; for invertible 2-cells this also holds for a left adjoint.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_retract`
* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_adjunction`
* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_adjunction'`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {a b c : M}

/-- The identity commutes with every 2-cell. -/
theorem commutes_id (A : θ.app a ⟶ θ'.app a) :
    F.map (𝟙 a) ◁ A ≫ (θ'.naturality (𝟙 a)).hom = (θ.naturality (𝟙 a)).hom ≫ A ▷ F'.map (𝟙 a) := by
  rw [← cancel_mono (θ'.app a ◁ (F'.mapId a).hom)]
  simp only [Category.assoc, θ'.naturality_id, ← whisker_exchange, θ.naturality_id_assoc]
  rw [whisker_exchange_assoc]
  simp

/-- A retract of a 1-morphism that commutes with 2-cells commutes with them. -/
theorem commutes_of_retract {f g : a ⟶ b} (r : Retract f g) {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b}
    (hg : F.map g ◁ B ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ A ▷ F'.map g) :
    F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f := by
  have h : F.map₂ r.i ▷ θ.app b ≫ F.map₂ r.r ▷ θ.app b = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, r.retract]
    simp
  rw [← Category.id_comp (F.map f ◁ B), ← h, ← Category.id_comp (θ.naturality f).hom, ← h]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, θ'.naturality_naturality, reassoc_of% hg,
    ← whisker_exchange, ← θ.naturality_naturality_assoc]

/-- The side of the law of a composite that has the 2-cell at the end. -/
theorem commutes_comp_source (f : a ⟶ b) (g : b ⟶ c) (C : θ.app c ⟶ θ'.app c) :
    (F.map (f ≫ g) ◁ C ≫ (θ'.naturality (f ≫ g)).hom) ≫ θ'.app a ◁ (F'.mapComp f g).hom =
      (F.mapComp f g).hom ▷ θ.app c ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (F.map g ◁ C ≫ (θ'.naturality g).hom) ≫ (α_ _ _ _).inv ≫
          (θ'.naturality f).hom ▷ F'.map g ≫ (α_ _ _ _).hom := by
  rw [Category.assoc, θ'.naturality_comp, whisker_exchange_assoc]
  simp

/-- The side of the law of a composite that has the 2-cell at the start, when the first factor
commutes. -/
theorem commutes_comp_target {f : a ⟶ b} (g : b ⟶ c) {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b}
    (hf : F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f) :
    ((θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g)) ≫ θ'.app a ◁ (F'.mapComp f g).hom =
      (F.mapComp f g).hom ▷ θ.app c ≫ (α_ _ _ _).hom ≫
        F.map f ◁ ((θ.naturality g).hom ≫ B ▷ F'.map g) ≫ (α_ _ _ _).inv ≫
          (θ'.naturality f).hom ▷ F'.map g ≫ (α_ _ _ _).hom := by
  have h : (F.map f ◁ B) ▷ F'.map g ≫ (θ'.naturality f).hom ▷ F'.map g =
      (θ.naturality f).hom ▷ F'.map g ≫ (A ▷ F'.map f) ▷ F'.map g := by
    rw [← comp_whiskerRight, hf, comp_whiskerRight]
  rw [Category.assoc, ← whisker_exchange, θ.naturality_comp_assoc, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc, associator_inv_naturality_middle_assoc, reassoc_of% h]
  rw [associator_naturality_left]

/-- If a 1-morphism `f` and a composite `f ≫ g` commute with 2-cells, then `g` commutes with them
after `f`. -/
theorem whiskerLeft_eq_of_commutes_comp {f : a ⟶ b} {g : b ⟶ c} {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b} {C : θ.app c ⟶ θ'.app c}
    (hf : F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f)
    (h : F.map (f ≫ g) ◁ C ≫ (θ'.naturality (f ≫ g)).hom =
      (θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g)) :
    F.map f ◁ (F.map g ◁ C ≫ (θ'.naturality g).hom) =
      F.map f ◁ ((θ.naturality g).hom ≫ B ▷ F'.map g) := by
  have h₁ := commutes_comp_source (θ := θ) (θ' := θ') f g C
  rw [h, commutes_comp_target g hf] at h₁
  simpa only [← Category.assoc, cancel_mono, cancel_epi] using h₁.symm

/-- The right adjoint of a 1-morphism that commutes with 2-cells commutes with them. -/
theorem commutes_of_adjunction {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b}
    (hf : F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f) :
    F.map g ◁ A ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ B ▷ F'.map g := by
  have h : F.map₂ adj.unit ▷ θ.app a ≫ F.map (f ≫ g) ◁ A ≫ (θ'.naturality (f ≫ g)).hom =
      F.map₂ adj.unit ▷ θ.app a ≫ (θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g) := by
    rw [← whisker_exchange_assoc, θ'.naturality_naturality, reassoc_of% commutes_id A,
      ← whisker_exchange, ← θ.naturality_naturality_assoc]
  have h' : F.map₂ adj.unit ▷ θ.app a ≫
      (F.map (f ≫ g) ◁ A ≫ (θ'.naturality (f ≫ g)).hom) ≫ θ'.app a ◁ (F'.mapComp f g).hom =
      F.map₂ adj.unit ▷ θ.app a ≫
        ((θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g)) ≫ θ'.app a ◁ (F'.mapComp f g).hom := by
    rw [← Category.assoc, h, Category.assoc]
  rw [commutes_comp_source, commutes_comp_target g hf] at h'
  simp only [← Category.assoc] at h'
  simp only [cancel_mono] at h'
  apply (F.mapAdjunction adj).homEquiv₁.symm.injective
  simp only [Adjunction.homEquiv₁_symm_apply, mapAdjunction_unit, comp_whiskerRight, Category.assoc]
  simp only [Category.assoc] at h'
  rw [h']

/-- The left adjoint of a 1-morphism that commutes with invertible 2-cells commutes with them. -/
theorem commutes_of_adjunction' {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {A : θ.app a ≅ θ'.app a}
    {B : θ.app b ≅ θ'.app b}
    (hg : F.map g ◁ A.hom ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ B.hom ▷ F'.map g) :
    F.map f ◁ B.hom ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A.hom ▷ F'.map f := by
  let X {x y : M} (u : x ⟶ y) (C : θ.app y ≅ θ'.app y) := whiskerLeftIso (F.map u) C ≪≫
    θ'.naturality u
  let Y {x y : M} (u : x ⟶ y) (C : θ.app x ≅ θ'.app x) := θ.naturality u ≪≫
    whiskerRightIso C (F'.map u)
  have h₁ : (X (g ≫ f) B).inv ≫ F.map₂ adj.counit ▷ θ.app b =
      (Y (g ≫ f) B).inv ≫ F.map₂ adj.counit ▷ θ.app b := by
    have h₂ : (X (g ≫ f) B).hom ≫ θ'.app b ◁ F'.map₂ adj.counit =
        F.map₂ adj.counit ▷ θ.app b ≫ (X (𝟙 b) B).hom := by
      simp only [X, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
      rw [← θ'.naturality_naturality, whisker_exchange_assoc]
    have h₃ : (Y (g ≫ f) B).hom ≫ θ'.app b ◁ F'.map₂ adj.counit =
        F.map₂ adj.counit ▷ θ.app b ≫ (X (𝟙 b) B).hom := by
      simp only [X, Y, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
      rw [commutes_id, θ.naturality_naturality_assoc, whisker_exchange]
    rw [← cancel_mono (X (𝟙 b) B).hom, Category.assoc, Category.assoc, ← h₂, Iso.inv_hom_id_assoc,
      h₂, ← h₃, Iso.inv_hom_id_assoc]
  let τ : F.map g ≫ θ'.app a ≫ F'.map f ≅ θ'.app b ≫ F'.map (g ≫ f) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (θ'.naturality g) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (F'.mapComp g f).symm
  have h₂ : F.map g ◁ (X f B).inv ≫ (α_ _ _ _).inv ≫ (F.mapComp g f).inv ▷ θ.app b =
      τ.hom ≫ (X (g ≫ f) B).inv := by
    rw [Iso.eq_comp_inv, ← cancel_epi (F.map g ◁ (X f B).hom)]
    have h := commutes_comp_source (θ := θ) (θ' := θ') g f B.hom
    rw [← cancel_mono (θ'.app b ◁ (F'.mapComp g f).hom)]
    simp only [X, τ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc] at h ⊢
    rw [h]
    simp
  have h₃ : F.map g ◁ (Y f A).inv ≫ (α_ _ _ _).inv ≫ (F.mapComp g f).inv ▷ θ.app b =
      τ.hom ≫ (Y (g ≫ f) B).inv := by
    rw [Iso.eq_comp_inv, ← cancel_epi (F.map g ◁ (Y f A).hom)]
    have h := commutes_comp_target (θ := θ) (θ' := θ') f hg
    rw [← cancel_mono (θ'.app b ◁ (F'.mapComp g f).hom)]
    simp only [Y, τ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc] at h ⊢
    rw [h]
    simp
  refine (Iso.inv_eq_inv (X f B) (Y f A)).1 ?_
  apply (F.mapAdjunction adj).homEquiv₁.injective
  simp only [Adjunction.homEquiv₁_apply, mapAdjunction_counit, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₁]

end CategoryTheory.Pseudofunctor.StrongTrans
