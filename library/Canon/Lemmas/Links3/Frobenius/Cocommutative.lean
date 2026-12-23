import Canon.Lemmas.Links3.Frobenius.Objects

/-!
# Commutative Frobenius objects are cocommutative

* `Published3.Frobenius.eq_copairing_comp`: a morphism `X ⟶ X ⊗ X` is determined by the pairing of
  its first leg with a further factor.
* `Published3.Frobenius.comul_braiding`: the comultiplication of a commutative Frobenius object of
  a symmetric monoidal category is cocommutative.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If `γ` and `p` satisfy a zigzag identity, a morphism `f : X ⟶ X ⊗ X` is determined by the
pairing of its first leg with a further factor. -/
theorem eq_copairing_comp {X : C} {γ : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}
    (h : γ ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv) (f : X ⟶ X ⊗ X) :
    f = (λ_ X).inv ≫ γ ▷ X ≫ (α_ X X X).hom ≫
      X ◁ (X ◁ f ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) :=
  calc f = (λ_ X).inv ≫ 𝟙_ C ◁ f ≫ (α_ _ _ _).inv ≫
        ((λ_ X).hom ≫ (ρ_ X).inv) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (λ_ X).hom := by monoidal
    _ = (λ_ X).inv ≫ (𝟙_ C ◁ f ≫ γ ▷ (X ⊗ X)) ≫ (α_ _ _ _).hom ≫
        X ◁ ((α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) := by
      rw [← h]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

section

variable (X : C) [FrobeniusObj X]

/-- The first leg of the comultiplication, paired with a further factor, gives the product. -/
theorem whiskerLeft_comul_pairing :
    X ◁ Δ[X] ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom = μ[X] := by
  have h := FrobeniusObj.mul_comul' X
  rw [comp_whiskerRight, Category.assoc, ← reassoc_of% h, ComonObj.counit_comul_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The second leg of the comultiplication, paired with a further factor, gives the product. -/
theorem comul_whiskerRight_pairing :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom = μ[X] := by
  have h := FrobeniusObj.mul_comul X
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% h,
    ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]

end

variable [SymmetricCategory C]

/-- Exchanging two factors and pairing another one with the first of them is pairing it with the
second of them. -/
theorem whiskerLeft_braiding_pairing {X : C} (p : X ⊗ X ⟶ 𝟙_ C) :
    X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom =
      (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom := by
  have h : p ▷ X ≫ (λ_ X).hom = (β_ (X ⊗ X) X).hom ≫ X ◁ p ≫ (ρ_ X).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]
  rw [h, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The comultiplication of a commutative Frobenius object is cocommutative. -/
theorem comul_braiding (X : C) [FrobeniusObj X] [IsCommMonObj X] :
    Δ[X] ≫ (β_ X X).hom = Δ[X] := by
  have hp : μ[X] ≫ ε[X] = (β_ X X).hom ≫ μ[X] ≫ ε[X] := by rw [IsCommMonObj.mul_comm_assoc]
  have h : X ◁ (Δ[X] ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom = μ[X] :=
    calc _ = X ◁ Δ[X] ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_braiding_pairing,
            BraidedCategory.braiding_tensor_right_hom]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc X (β_ X X).hom, ← hp]
      _ = (β_ X X).hom ≫ μ[X] := by
        rw [BraidedCategory.braiding_naturality_right_assoc, comul_whiskerRight_pairing]
      _ = μ[X] := IsCommMonObj.mul_comm X
  rw [eq_copairing_comp (zigzag_left X) (Δ[X] ≫ (β_ X X).hom), h, ← whiskerLeft_comul_pairing X,
    ← eq_copairing_comp (zigzag_left X) Δ[X]]

end Published3.Frobenius
