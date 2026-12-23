/-
Ribbon graphs whose colours are isomorphic to the unit object.
-/
import Canon.Lemmas.RibbonDiagram.DrawnParts
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Ribbon graphs with colours isomorphic to the unit object

An isomorphism of every colour with the unit object trivialises the rows of a ribbon graph, and the
functor of Reshetikhin and Turaev respects these trivialisations when the coupons do.  So a closed
graph whose colours are isomorphic to the unit object has the value one when its coupons respect
the isomorphisms.

## Main definitions

* `FurtherTheory.UnitColours.IsUnital`: coupons that respect the trivialisations.

## Main results

* `FurtherTheory.UnitColours.eval_comp_rowMap`: the functor respects the trivialisations.
* `FurtherTheory.UnitColours.eval_eq_id`: closed graphs.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonDiagramB RibbonGraphB

noncomputable section

namespace FurtherTheory.UnitColours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (t : ∀ V : C, V ⟶ 𝟙_ C) (s : ∀ V : C, 𝟙_ C ⟶ V)

/-- The morphism from a signed colour to the unit object: that of the colour, or its mate. -/
def signMap : ∀ a : C × Bool, signedObj a ⟶ 𝟙_ C
  | (V, true) => t V
  | (V, false) => (ρ_ Vᘁ).inv ≫ Vᘁ ◁ s V ≫ ε_ V Vᘁ

/-- The morphism from a row to the unit object. -/
def rowMap : ∀ X : FreeMonoidalCategory (C × Bool), RibbonDiagramB.obj X ⟶ 𝟙_ C
  | .of a => signMap t s a
  | .unit => 𝟙 (𝟙_ C)
  | .tensor X Y => (rowMap X ⊗ₘ rowMap Y) ≫ (λ_ (𝟙_ C)).hom

/-- The coupon with the given edges at the bottom and at the top and the given colour respects the
morphisms to the unit object. -/
def IsUnital (x : List (C × Bool) × List (C × Bool) × Arrow C) : Prop :=
  ∃ (X Y : FreeMonoidalCategory (C × Bool)) (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y),
    (ends X, ends Y, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) = x ∧
      f ≫ rowMap t s Y = rowMap t s X

omit [RightRigidCategory C] in
/-- Products of morphisms over the unit object are morphisms over the unit object. -/
theorem tensorHom_comp_unit {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} {a : X ⟶ 𝟙_ C}
    {a' : X' ⟶ 𝟙_ C} {b : Y ⟶ 𝟙_ C} {b' : Y' ⟶ 𝟙_ C} (hf : f ≫ a' = a) (hg : g ≫ b' = b) :
    (f ⊗ₘ g) ≫ (a' ⊗ₘ b') ≫ (λ_ (𝟙_ C)).hom = (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom := by
  rw [← hf, ← hg, ← Category.assoc, tensorHom_comp_tensorHom]

/-- Rebracketings respect the morphisms to the unit object. -/
theorem project_map_comp_rowMap {X Y : FreeMonoidalCategory (C × Bool)} (f : X ⟶ Y) :
    (FreeMonoidalCategory.project signedObj).map f ≫ rowMap t s Y = rowMap t s X := by
  induction f using Quotient.inductionOn with
  | _ f =>
    induction f with
    | id X => exact Category.id_comp _
    | α_hom X Y Z =>
      change (α_ _ _ _).hom ≫ (rowMap t s X ⊗ₘ ((rowMap t s Y ⊗ₘ rowMap t s Z) ≫ (λ_ _).hom)) ≫
        (λ_ _).hom = (((rowMap t s X ⊗ₘ rowMap t s Y) ≫ (λ_ _).hom) ⊗ₘ rowMap t s Z) ≫ (λ_ _).hom
      monoidal
    | α_inv X Y Z =>
      change (α_ _ _ _).inv ≫ (((rowMap t s X ⊗ₘ rowMap t s Y) ≫ (λ_ _).hom) ⊗ₘ rowMap t s Z) ≫
        (λ_ _).hom = (rowMap t s X ⊗ₘ ((rowMap t s Y ⊗ₘ rowMap t s Z) ≫ (λ_ _).hom)) ≫ (λ_ _).hom
      monoidal
    | l_hom X =>
      change (λ_ _).hom ≫ rowMap t s X = (𝟙 _ ⊗ₘ rowMap t s X) ≫ (λ_ _).hom
      monoidal
    | l_inv X =>
      change (λ_ _).inv ≫ (𝟙 _ ⊗ₘ rowMap t s X) ≫ (λ_ _).hom = rowMap t s X
      monoidal
    | ρ_hom X =>
      change (ρ_ _).hom ≫ rowMap t s X = (rowMap t s X ⊗ₘ 𝟙 _) ≫ (λ_ _).hom
      monoidal
    | ρ_inv X =>
      change (ρ_ _).inv ≫ (rowMap t s X ⊗ₘ 𝟙 _) ≫ (λ_ _).hom = rowMap t s X
      monoidal
    | comp f g ih₁ ih₂ => exact (Category.assoc _ _ _).trans ((congrArg _ ih₂).trans ih₁)
    | @whiskerLeft X Y Y' f ih =>
      exact (congrArg (· ≫ _) (id_tensorHom _ _).symm).trans
        (tensorHom_comp_unit (Category.id_comp _) ih)
    | @whiskerRight X X' f Y ih =>
      exact (congrArg (· ≫ _) (tensorHom_id _ _).symm).trans
        (tensorHom_comp_unit ih (Category.id_comp _))
    | tensor f g ih₁ ih₂ => exact tensorHom_comp_unit ih₁ ih₂

variable {t s}

/-- A cup over an invertible colour respects the morphisms to the unit object. -/
theorem cup_comp_rowMap {V : C} (h : s V ≫ t V = 𝟙 (𝟙_ C)) :
    η_ V Vᘁ ≫ (signMap t s (V, true) ⊗ₘ signMap t s (V, false)) ≫ (λ_ (𝟙_ C)).hom =
      𝟙 (𝟙_ C) := by
  have e : η_ V Vᘁ ≫ V ◁ ((ρ_ Vᘁ).inv ≫ Vᘁ ◁ s V ≫ ε_ V Vᘁ) ≫ (ρ_ V).hom = s V :=
    calc
      _ = (λ_ (𝟙_ C)).inv ≫ (η_ V Vᘁ ▷ 𝟙_ C ≫ (V ⊗ Vᘁ) ◁ s V) ≫ (α_ V Vᘁ V).hom ≫
          V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom := by monoidal
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ s V ≫ η_ V Vᘁ ▷ V) ≫ (α_ V Vᘁ V).hom ≫
          V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom := by rw [whisker_exchange]
      _ = s V ≫ (λ_ V).inv ≫ (η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ) ≫ (ρ_ V).hom := by
        monoidal
      _ = s V := by simp [ExactPairing.evaluation_coevaluation]
  change η_ V Vᘁ ≫ (t V ⊗ₘ ((ρ_ Vᘁ).inv ≫ Vᘁ ◁ s V ≫ ε_ V Vᘁ)) ≫ (λ_ (𝟙_ C)).hom = _
  rw [tensorHom_def']
  calc
    _ = (η_ V Vᘁ ≫ V ◁ ((ρ_ Vᘁ).inv ≫ Vᘁ ◁ s V ≫ ε_ V Vᘁ) ≫ (ρ_ V).hom) ≫ t V := by monoidal
    _ = _ := by rw [e, h]

/-- A cap over an invertible colour respects the morphisms to the unit object. -/
theorem cap_eq_rowMap {V : C} (h : t V ≫ s V = 𝟙 V) :
    ε_ V Vᘁ = (signMap t s (V, false) ⊗ₘ signMap t s (V, true)) ≫ (λ_ (𝟙_ C)).hom := by
  change _ = (((ρ_ Vᘁ).inv ≫ Vᘁ ◁ s V ≫ ε_ V Vᘁ) ⊗ₘ t V) ≫ (λ_ (𝟙_ C)).hom
  rw [tensorHom_def']
  calc
    _ = Vᘁ ◁ (t V ≫ s V) ≫ ε_ V Vᘁ := by rw [h, whiskerLeft_id, Category.id_comp]
    _ = _ := by monoidal

/-- Rows with the same signed colours are rebracketings of one another. -/
theorem nonempty_hom_of_ends_eq {X Y : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y) :
    Nonempty (X ⟶ Y) := by
  obtain ⟨a, -⟩ := exists_rowMap_eq_rowIso X
  obtain ⟨b, -⟩ := exists_rowMap_eq_rowIso Y
  exact ⟨inv a ≫ eqToHom (congrArg listRow h) ≫ b⟩

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The functor of Reshetikhin and Turaev respects the morphisms to the unit object on a graph whose
coupons respect them and whose colours are invertible by them. -/
theorem eval_comp_rowMap (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (hT : ∀ x ∈ couponRows T, IsUnital t s x)
    (hts : ∀ V ∈ strandColours T, t V ≫ s V = 𝟙 V)
    (hst : ∀ V ∈ strandColours T, s V ≫ t V = 𝟙 (𝟙_ C)) :
    eval θ T ≫ rowMap t s Y = rowMap t s X := by
  induction T with
  | id X => exact Category.id_comp _
  | comp f g ihf ihg =>
    exact (Category.assoc _ _ _).trans ((congrArg _ (ihg (fun x h => hT x (Or.inr h))
      (fun V h => hts V (Or.inr h)) fun V h => hst V (Or.inr h))).trans
        (ihf (fun x h => hT x (Or.inl h)) (fun V h => hts V (Or.inl h))
          fun V h => hst V (Or.inl h)))
  | tensor f g ihf ihg =>
    exact tensorHom_comp_unit
      (ihf (fun x h => hT x (Or.inl h)) (fun V h => hts V (Or.inl h)) fun V h => hst V (Or.inl h))
      (ihg (fun x h => hT x (Or.inr h)) (fun V h => hts V (Or.inr h)) fun V h => hst V (Or.inr h))
  | struct f => exact project_map_comp_rowMap t s f
  | crossing X Y =>
    change (β_ _ _).hom ≫ (rowMap t s Y ⊗ₘ rowMap t s X) ≫ (λ_ _).hom = _
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality, braiding_unit_unit,
      Category.comp_id]
    rfl
  | crossingInv X Y =>
    change (β_ _ _).inv ≫ (rowMap t s X ⊗ₘ rowMap t s Y) ≫ (λ_ _).hom =
      (rowMap t s Y ⊗ₘ rowMap t s X) ≫ (λ_ _).hom
    rw [Iso.inv_comp_eq, ← Category.assoc, ← BraidedCategory.braiding_naturality,
      braiding_unit_unit, Category.comp_id]
  | twist X =>
    have h := θ.hom.naturality (rowMap t s X)
    exact h.symm.trans ((congrArg _ hθ).trans (Category.comp_id _))
  | twistInv X =>
    have h := θ.inv.naturality (rowMap t s X)
    have e : θ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
      have := θ.inv_hom_id_app (𝟙_ C)
      rw [hθ] at this
      exact (Category.comp_id _).symm.trans this
    exact h.symm.trans ((congrArg _ e).trans (Category.comp_id _))
  | cup V => exact cup_comp_rowMap (hst V rfl)
  | cap V => exact (Category.comp_id _).trans (cap_eq_rowMap (hts V rfl))
  | coupon X Y f =>
    obtain ⟨X', Y', f', hx, hf⟩ := hT _ rfl
    simp only [Prod.mk.injEq] at hx
    obtain ⟨a⟩ := nonempty_hom_of_ends_eq hx.1.symm
    obtain ⟨b⟩ := nonempty_hom_of_ends_eq hx.2.1.symm
    obtain ⟨a, b, e⟩ := evalAgrees_coupon (θ := θ) a b f f' hx.2.2.symm
    have ha := project_map_comp_rowMap t s a
    have hb := project_map_comp_rowMap t s b
    rw [← hb, ← ha, ← hf]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- A closed graph whose colours are isomorphic to the unit object by morphisms that its coupons
respect has the value one. -/
theorem eval_eq_id (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hT : ∀ x ∈ couponRows T, IsUnital t s x) (hts : ∀ V ∈ strandColours T, t V ≫ s V = 𝟙 V)
    (hst : ∀ V ∈ strandColours T, s V ≫ t V = 𝟙 (𝟙_ C)) : eval θ T = 𝟙 (𝟙_ C) :=
  (Category.comp_id _).symm.trans (eval_comp_rowMap θ hθ T hT hts hst)

end FurtherTheory.UnitColours
