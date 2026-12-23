/-
The integrals of a Hopf object of a symmetric monoidal category: Kuperberg's Lemmas 3.4–3.8.
-/
import Canon.Lemmas.Kuperberg.IntegralsOpposite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Integrals of a Hopf object

Let `P` be a system of integrals of a Hopf object `H` of a symmetric monoidal category. In
Sweedler notation, with `e = e_R`, `μ = μ_R` and `e' = e_L`:

* `S x = μ(e₁ x) e₂`, and `x ↦ μ(x e'₁) e'₂` is inverse to it, so the antipode is invertible;
* a right cointegral is `μ` of it times `e`, and `S e' = e`;
* the dual phase element `α` satisfies `x e = α(x) e` and respects products, and the phase
  element is group-like.

## Main results

* `Kuperberg.Integrals.antipodeFormula_eq`, `Kuperberg.Integrals.antipodeIso`.
* `Kuperberg.Integrals.eq_comp_rightCointegral_of_mul`,
  `Kuperberg.Integrals.leftCointegral_antipode`.
* `Kuperberg.Integrals.mul_rightCointegral`, `Kuperberg.Integrals.mul_dualPhase`,
  `Kuperberg.Integrals.phase_comul`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A factor which waits at the right of a composite can be carried to its end. -/
theorem whiskerRight_comp_tensorμ {A B X Y Z : C} (u : 𝟙_ C ⟶ A ⊗ B) (f : A ⊗ X ⟶ 𝟙_ C)
    (m : B ⊗ Y ⟶ Z) :
    ((λ_ X).inv ≫ u ▷ X ≫ (α_ A B X).hom ≫ A ◁ (β_ B X).hom ≫ (α_ A X B).inv ≫ f ▷ B ≫
        (λ_ B).hom) ▷ Y ≫ m =
      (λ_ (X ⊗ Y)).inv ≫ u ▷ (X ⊗ Y) ≫ tensorμ A B X Y ≫ (f ⊗ₘ m) ≫ (λ_ Z).hom := by
  simp only [tensorμ, tensorHom_def, comp_whiskerRight, Category.assoc]
  monoidal

/-- A product with two factors of a pair can be taken before the pair is formed. -/
theorem whiskerLeft_comp_tensorμ {A B X Y Z W V : C} (u : 𝟙_ C ⟶ A ⊗ B) (m₁ : X ⊗ A ⟶ W)
    (m₂ : Y ⊗ B ⟶ V) (f : Z ⊗ W ⟶ 𝟙_ C) :
    Z ◁ ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ u ≫ tensorμ X Y A B ≫ (m₁ ⊗ₘ m₂)) ≫ (α_ Z W V).inv ≫
        f ▷ V ≫ (λ_ V).hom =
      (α_ Z X Y).inv ≫ (ρ_ ((Z ⊗ X) ⊗ Y)).inv ≫ ((Z ⊗ X) ⊗ Y) ◁ u ≫ tensorμ (Z ⊗ X) Y A B ≫
        (((α_ Z X A).hom ≫ Z ◁ m₁ ≫ f) ⊗ₘ m₂) ≫ (λ_ V).hom := by
  simp only [tensorμ, tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

/-- A morphism on the first factor can be taken before a pair is formed. -/
theorem whiskerRight_comp_tensorμ' {A B X' X Y V : C} (u : 𝟙_ C ⟶ A ⊗ B) (j : X' ⟶ X)
    (f : X ⊗ A ⟶ 𝟙_ C) (m : Y ⊗ B ⟶ V) :
    (ρ_ (X' ⊗ Y)).inv ≫ (X' ⊗ Y) ◁ u ≫ tensorμ X' Y A B ≫ ((j ▷ A ≫ f) ⊗ₘ m) ≫ (λ_ V).hom =
      j ▷ Y ≫ (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ u ≫ tensorμ X Y A B ≫ (f ⊗ₘ m) ≫ (λ_ V).hom := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← tensorHom_id (j ▷ Y),
    ← tensorHom_id j Y, ← id_tensorHom_id, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    id_tensorHom_id, Category.id_comp, tensorHom_id]

/-- A pair whose first member is absorbed by a form. -/
theorem tensorμ_leftUnitor {A B Y V : C} (u : 𝟙_ C ⟶ A ⊗ B) (f : A ⟶ 𝟙_ C) (m : Y ⊗ B ⟶ V) :
    (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ (𝟙_ C ⊗ Y) ◁ u ≫ tensorμ (𝟙_ C) Y A B ≫
        (((λ_ A).hom ≫ f) ⊗ₘ m) ≫ (λ_ V).hom =
      (ρ_ Y).inv ≫ Y ◁ (u ≫ f ▷ B ≫ (λ_ B).hom) ≫ m := by
  have h : (β_ Y A).hom ≫ f ▷ Y = Y ◁ f ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
    rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  have h' : (ρ_ Y).inv ≫ Y ◁ u ≫ (α_ Y A B).inv ≫ ((β_ Y A).hom ≫ f ▷ Y) ▷ B ≫
      (λ_ Y).hom ▷ B ≫ m = (ρ_ Y).inv ≫ Y ◁ (u ≫ f ▷ B ≫ (λ_ B).hom) ≫ m := by
    rw [h]
    monoidal
  rw [← h']
  simp only [tensorμ, tensorHom_def, comp_whiskerRight, Category.assoc]
  monoidal

namespace Integrals

variable {H : C} [HopfObj H] (P : Integrals H)

/-- The map `x ↦ μ_R(e₁ x) e₂`, for the right cointegral `e`. -/
def antipodeFormula : H ⟶ H :=
  (λ_ H).inv ≫ (P.rightCointegral ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫
    (α_ H H H).inv ≫ (μ ≫ P.rightIntegral) ▷ H ≫ (λ_ H).hom

/-- The map `x ↦ μ_R(x e'₁) e'₂`, for the left cointegral `e'`. -/
def antipodeInv : H ⟶ H :=
  (ρ_ H).inv ≫ H ◁ (P.leftCointegral ≫ Δ) ≫ (α_ H H H).inv ≫ (μ ≫ P.rightIntegral) ▷ H ≫
    (λ_ H).hom

/-- The antipode through the integrals: `S x = μ_R(e₁ x) e₂`. -/
theorem antipodeFormula_eq : P.antipodeFormula = 𝒮 := by
  refine left_inv_eq_right_inv (M := Conv H H) (a := 𝟙 H) ?_ ?_
  · change Δ ≫ P.antipodeFormula ▷ H ≫ H ◁ 𝟙 H ≫ μ = ε ≫ η
    have h : (λ_ H).inv ≫ P.rightCointegral ▷ H ≫ μ ≫ Δ ≫ P.rightIntegral ▷ H ≫ (λ_ H).hom =
        ε ≫ η := by
      rw [reassoc_of% P.rightCointegral_mul, P.comul_rightIntegral,
        reassoc_of% P.rightCointegral_rightIntegral]
    rw [whiskerLeft_id, Category.id_comp, antipodeFormula, whiskerRight_comp_tensorμ, ← h,
      BimonObj.mul_comul_assoc]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc]
  · change Δ ≫ 𝟙 H ▷ H ≫ H ◁ 𝒮 ≫ μ = ε ≫ η
    rw [id_whiskerRight, Category.id_comp, HopfObj.antipode_right]

/-- `x = μ_R(S x e'₁) e'₂`: the map `Kuperberg.Integrals.antipodeInv` undoes the antipode. -/
theorem antipode_antipodeInv : 𝒮 ≫ P.antipodeInv = 𝟙 H := by
  -- both sides are `x ↦ μ_R(S x₁ (x₂ e')₁) (x₂ e')₂`
  have e₁ : Δ ≫ H ◁ ((ρ_ H).inv ≫ H ◁ P.leftCointegral ≫ μ ≫ Δ) ≫ (α_ H H H).inv ≫
      (𝒮 ▷ H ≫ μ ≫ P.rightIntegral) ▷ H ≫ (λ_ H).hom = 𝒮 ≫ P.antipodeInv := by
    rw [reassoc_of% P.leftCointegral_mul, whiskerLeft_comp, Category.assoc,
      reassoc_of% ComonObj.comul_counit (X := H), antipodeInv]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  rw [← e₁, BimonObj.mul_comul]
  have e₂ : (ρ_ H).inv ≫ H ◁ P.leftCointegral ≫ (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (μ ⊗ₘ μ) =
      Δ ≫ (ρ_ (H ⊗ H)).inv ≫ (H ⊗ H) ◁ (P.leftCointegral ≫ Δ) ≫ tensorμ H H H H ≫ (μ ⊗ₘ μ) := by
    simp only [tensorHom_def Δ Δ, Category.assoc]
    rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, whiskerLeft_comp_assoc]
  rw [e₂, whiskerLeft_comp, Category.assoc, whiskerLeft_comp_tensorμ,
    whisker_exchange_assoc, MonObj.mul_assoc_flip_assoc, associator_inv_naturality_left_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, whiskerRight_comp_tensorμ',
    ComonObj.comul_assoc_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc (Δ : H ⟶ H ⊗ H), HopfObj.antipode_left, comp_whiskerRight_assoc,
    ComonObj.counit_comul_assoc, ← whiskerRight_comp_tensorμ', MonObj.one_mul_assoc,
    tensorμ_leftUnitor]
  have h : (P.leftCointegral ≫ Δ) ≫ P.rightIntegral ▷ H ≫ (λ_ H).hom = η := by
    rw [Category.assoc, P.comul_rightIntegral, reassoc_of% P.leftCointegral_rightIntegral]
  rw [h, MonObj.mul_one, Iso.inv_hom_id]

/-- The map `Kuperberg.Integrals.antipodeInv` is also a right inverse of the antipode: the dual
of `Kuperberg.Integrals.antipode_antipodeInv`. -/
theorem antipodeInv_antipode : P.antipodeInv ≫ 𝒮 = 𝟙 H := by
  let : HopfObj (Opposite.op H) := opHopfObj H
  have h : (P.op.antipodeInv).unop ≫ 𝒮 = 𝟙 H :=
    congrArg Quiver.Hom.unop P.op.antipode_antipodeInv
  have h' : P.antipodeInv = (P.op.antipodeInv).unop := by
    rw [← Category.id_comp P.antipodeInv, ← h, Category.assoc, antipode_antipodeInv,
      Category.comp_id]
  rw [h', h]

/-- The antipode as an isomorphism. -/
@[simps]
def antipodeIso : H ≅ H where
  hom := 𝒮
  inv := P.antipodeInv
  hom_inv_id := P.antipode_antipodeInv
  inv_hom_id := P.antipodeInv_antipode

/-- A family of right cointegrals is `μ_R` of it times the left cointegral, after the inverse of
the antipode. -/
theorem comp_antipodeInv_of_mul {Z : C} (g : Z ⟶ H)
    (hg : g ▷ H ≫ μ = Z ◁ ε ≫ (ρ_ Z).hom ≫ g) :
    g ≫ P.antipodeInv = g ≫ P.rightIntegral ≫ P.leftCointegral := by
  have h : (ρ_ Z).inv ≫ Z ◁ (P.leftCointegral ≫ Δ ≫ ε ▷ H ≫ (λ_ H).hom) ≫
      (g ≫ P.rightIntegral) ▷ H ≫ (λ_ H).hom = g ≫ P.rightIntegral ≫ P.leftCointegral := by
    rw [ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, Category.assoc, leftUnitor_naturality, unitors_equal,
      Iso.inv_hom_id_assoc]
  rw [← h, antipodeInv]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (g ▷ H), hg]
  monoidal

/-- The right cointegral is a family of right cointegrals indexed by the unit object. -/
theorem rightCointegral_whisker_mul :
    P.rightCointegral ▷ H ≫ μ = 𝟙_ C ◁ ε ≫ (ρ_ (𝟙_ C)).hom ≫ P.rightCointegral := by
  rw [← cancel_epi (λ_ H).inv, P.rightCointegral_mul, ← leftUnitor_inv_naturality_assoc,
    ← unitors_equal, Iso.inv_hom_id_assoc]

/-- **Uniqueness of right cointegrals.** A family `g` of right cointegrals is `μ_R ∘ g` times
`e_R`. -/
theorem eq_comp_rightCointegral_of_mul {Z : C} (g : Z ⟶ H)
    (hg : g ▷ H ≫ μ = Z ◁ ε ≫ (ρ_ Z).hom ≫ g) :
    g = g ≫ P.rightIntegral ≫ P.rightCointegral := by
  have h : P.rightCointegral ≫ P.antipodeInv = P.leftCointegral := by
    rw [comp_antipodeInv_of_mul P _ P.rightCointegral_whisker_mul, reassoc_of% P.rightCointegral_rightIntegral]
  rw [← cancel_mono P.antipodeIso.inv]
  simp only [antipodeIso_inv, Category.assoc, h]
  exact P.comp_antipodeInv_of_mul g hg

/-- The antipode sends the left cointegral to the right one. -/
theorem leftCointegral_antipode : P.leftCointegral ≫ 𝒮 = P.rightCointegral := by
  have h := P.comp_antipodeInv_of_mul _ P.rightCointegral_whisker_mul
  rw [reassoc_of% P.rightCointegral_rightIntegral] at h
  rw [← h, Category.assoc, antipodeInv_antipode, Category.comp_id]

/-- `x e_R = α(x) e_R`. -/
theorem mul_rightCointegral :
    (ρ_ H).inv ≫ H ◁ P.rightCointegral ≫ μ = P.dualPhase ≫ P.rightCointegral := by
  have hg : ((ρ_ H).inv ≫ H ◁ P.rightCointegral ≫ μ) ▷ H ≫ μ =
      H ◁ ε ≫ (ρ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ P.rightCointegral ≫ μ := by
    rw [Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, ← P.rightCointegral_mul]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonObj.mul_assoc]
    monoidal
  have h := P.eq_comp_rightCointegral_of_mul _ hg
  simpa [dualPhase] using h

/-- The dual phase element is multiplicative. -/
theorem mul_dualPhase : μ ≫ P.dualPhase = (P.dualPhase ⊗ₘ P.dualPhase) ≫ (λ_ (𝟙_ C)).hom := by
  have h : μ ≫ P.dualPhase ≫ P.rightCointegral =
      ((P.dualPhase ⊗ₘ P.dualPhase) ≫ (λ_ (𝟙_ C)).hom) ≫ P.rightCointegral := by
    rw [← P.mul_rightCointegral, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      MonObj.mul_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
    have e : (ρ_ (H ⊗ H)).inv ≫ (α_ H H (𝟙_ C)).hom = H ◁ (ρ_ H).inv := by monoidal
    rw [reassoc_of% e, ← whiskerLeft_comp_assoc, P.mul_rightCointegral, whiskerLeft_comp_assoc,
      tensorHom_def', Category.assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (ρ_ H).inv, P.mul_rightCointegral, unitors_equal,
      rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  calc μ ≫ P.dualPhase = (μ ≫ P.dualPhase ≫ P.rightCointegral) ≫ P.rightIntegral := by
        simp only [Category.assoc, P.rightCointegral_rightIntegral, Category.comp_id]
    _ = _ := by
        rw [h]
        simp only [Category.assoc, P.rightCointegral_rightIntegral, Category.comp_id]

/-- The dual phase element is `1` at the unit. -/
theorem one_dualPhase : η ≫ P.dualPhase = 𝟙 (𝟙_ C) := by
  rw [dualPhase, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    MonObj.one_mul_assoc, leftUnitor_naturality_assoc, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc, P.rightCointegral_rightIntegral]

/-- The phase element is group-like. -/
theorem phase_comul : P.phase ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (P.phase ⊗ₘ P.phase) := by
  let : HopfObj (Opposite.op H) := opHopfObj H
  have h := congrArg Quiver.Hom.unop P.op.mul_dualPhase
  simpa [op_dualPhase, op_mul] using h

/-- The counit is `1` at the phase element. -/
theorem phase_counit : P.phase ≫ ε = 𝟙 (𝟙_ C) := by
  let : HopfObj (Opposite.op H) := opHopfObj H
  have h := congrArg Quiver.Hom.unop P.op.one_dualPhase
  simpa [op_dualPhase, op_one] using h

end Integrals

end Kuperberg
