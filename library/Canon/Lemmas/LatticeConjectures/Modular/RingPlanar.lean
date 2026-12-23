import Canon.Lemmas.LatticeConjectures.Modular.RingVertex

/-!
# The word of rings round a vertex without crossings

In the word of an open vertex with rings on its three edges every crossing is with a part that
is created from or annihilated to the unit, so the word is planar: the word of the root ring,
with the word of the vertex capped on it inside and the two legs bent.

## Main results

* `LatticeConjectures.Modular.rootInsert`, `LatticeConjectures.Modular.legsBend`
* `LatticeConjectures.Modular.ringVertexWord_eq_planar`
-/

open CategoryTheory MonoidalCategory

namespace LatticeConjectures.Modular

universe v u

section Planar

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A word created inside the root ring and capped against its side. -/
def rootInsert {L S E R X : D} (eR : 𝟙_ D ⟶ L ⊗ (S ⊗ E)) (n : 𝟙_ D ⟶ R ⊗ X)
    (ev : S ⊗ R ⟶ 𝟙_ D) : 𝟙_ D ⟶ L ⊗ (X ⊗ E) :=
  eR ≫ L ◁ (((ρ_ S).inv ≫ S ◁ n ≫ (α_ S R X).inv ≫ ev ▷ X ≫ (λ_ X).hom) ▷ E)

/-- The legs of a vertex bent, their ends handed to the corners. -/
def legsBend {L K₀ A K₁ B K₂ E EA qA EB qB : D} (ηA : 𝟙_ D ⟶ EA ⊗ qA)
    (ηB : 𝟙_ D ⟶ EB ⊗ qB) :
    L ⊗ ((K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ E) ⟶
      ((L ⊗ K₀) ⊗ (A ⊗ EA)) ⊗ ((qA ⊗ (K₁ ⊗ (B ⊗ EB))) ⊗ (qB ⊗ (K₂ ⊗ E))) :=
  L ◁ ((α_ K₀ _ E).hom ≫ K₀ ◁ ((α_ A _ E).hom ≫
      A ◁ ((α_ K₁ _ E).hom ≫ K₁ ◁ (α_ B K₂ E).hom))) ≫
    (α_ L K₀ _).inv ≫ (L ⊗ K₀) ◁ (((ρ_ A).inv ≫ A ◁ ηA ≫ (α_ A EA qA).inv) ▷ _ ≫
      (α_ (A ⊗ EA) qA _).hom ≫ (A ⊗ EA) ◁ (qA ◁ (K₁ ◁ (((ρ_ B).inv ≫ B ◁ ηB ≫
        (α_ B EB qB).inv) ▷ _ ≫ (α_ (B ⊗ EB) qB _).hom) ≫ (α_ K₁ _ _).inv) ≫
          (α_ qA _ _).inv)) ≫
    (α_ (L ⊗ K₀) _ _).inv

end Planar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- What is created from the unit is braided freely. -/
theorem whiskerLeft_comp_braiding (E : C) {X : C} (n : 𝟙_ C ⟶ X) :
    E ◁ n ≫ (β_ E X).hom = (ρ_ E).hom ≫ (λ_ E).inv ≫ n ▷ E ∧
      E ◁ n ≫ (β_ X E).inv = (ρ_ E).hom ≫ (λ_ E).inv ≫ n ▷ E := by
  rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
    BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
  simp

/-- What is annihilated to the unit is braided freely. -/
theorem braiding_comp_whiskerRight {p : C} (L : C) (ev : p ⟶ 𝟙_ C) :
    (β_ L p).hom ≫ ev ▷ L = L ◁ ev ≫ (ρ_ L).hom ≫ (λ_ L).inv ∧
      (β_ p L).inv ≫ ev ▷ L = L ◁ ev ≫ (ρ_ L).hom ≫ (λ_ L).inv := by
  rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
    ← BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
  simp

/-- A word created from the unit crosses freely. -/
theorem whiskerLeft_comp_crossing (E : C × C) {X : C × C} (n : 𝟙_ (C × C) ⟶ X) :
    E ◁ n ≫ (crossing E X).hom = (ρ_ E).hom ≫ (λ_ E).inv ≫ n ▷ E :=
  Prod.ext (whiskerLeft_comp_braiding E.1 n.1).2 (whiskerLeft_comp_braiding E.2 n.2).1

/-- A word annihilated to the unit crosses freely. -/
theorem crossing_inv_comp_whiskerRight {p : C × C} (L : C × C) (ev : p ⟶ 𝟙_ (C × C)) :
    (crossing p L).inv ≫ ev ▷ L = L ◁ ev ≫ (ρ_ L).hom ≫ (λ_ L).inv :=
  Prod.ext (braiding_comp_whiskerRight L.1 ev.1).1 (braiding_comp_whiskerRight L.2 ev.2).2

/-- A word capped after it has moved past a factor. -/
theorem shift_inv_comp_cap {L X : C × C} {p : C × C} (ev : p ⟶ 𝟙_ (C × C)) :
    (shift p L X).inv ≫ ev ▷ _ ≫ (λ_ _).hom = L ◁ (ev ▷ X ≫ (λ_ X).hom) := by
  have h : (shift p L X).inv =
      (α_ L p X).inv ≫ (crossing p L).inv ▷ X ≫ (α_ p L X).hom := by
    simp [shift]
  rw [h]
  simp only [Category.assoc]
  rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    crossing_inv_comp_whiskerRight]
  monoidal

/-- A word created inside a ring and moved past its end. -/
theorem create_inside {L S E R Z : C × C} (eR : 𝟙_ (C × C) ⟶ L ⊗ (S ⊗ E))
    (n : 𝟙_ (C × C) ⟶ R ⊗ Z) :
    (λ_ (𝟙_ (C × C))).inv ≫ (eR ⊗ₘ n) ≫ (α_ L (S ⊗ E) _).hom ≫
        L ◁ ((α_ S E _).hom ≫ S ◁ ((crossing E (R ⊗ Z)).hom ≫ (α_ R Z E).hom)) =
      eR ≫ L ◁ (S ◁ ((λ_ E).inv ≫ n ▷ E ≫ (α_ R Z E).hom)) := by
  calc _ = eR ≫ 𝟙 _ ⊗≫ L ◁ (S ◁ (E ◁ n ≫ (crossing E (R ⊗ Z)).hom ≫
        (α_ R Z E).hom)) := by
        rw [tensorHom_def]
        monoidal
    _ = _ := by
        rw [reassoc_of% (whiskerLeft_comp_crossing E n)]
        monoidal

variable {LR SR ER R K₀ A K₁ B K₂ EA qA EB qB : C × C}
  [ExactPairing EA qA] [ExactPairing EB qB]

/-- **The word of rings round a vertex is planar.** -/
theorem ringVertexWord_eq_planar (eR : 𝟙_ (C × C) ⟶ LR ⊗ (SR ⊗ ER))
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (ev : SR ⊗ R ⟶ 𝟙_ (C × C)) :
    ringVertexWord eR n ev EA qA EB qB ≫ (λ_ _).hom ≫
        ((LR ⊗ K₀) ⊗ (A ⊗ EA)) ◁ ((λ_ _).hom ≫
          (qA ⊗ (K₁ ⊗ (B ⊗ EB))) ◁ (λ_ (qB ⊗ (K₂ ⊗ ER))).hom) =
      rootInsert eR n ev ≫ legsBend (ExactPairing.coevaluation EA qA)
        (ExactPairing.coevaluation EB qB) := by
  have hroot : ((λ_ (𝟙_ (C × C))).inv ≫ (eR ⊗ₘ n) ≫
        rootEdgeShuffle LR SR ER R K₀ A K₁ B K₂) ≫ ev ▷ _ ≫ (λ_ _).hom =
      rootInsert eR n ev ≫ LR ◁ wordAppend K₀ A K₁ B K₂ ER ≫ (α_ LR K₀ _).inv := by
    simp only [rootEdgeShuffle, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% shift_inv_comp_cap ev]
    calc _ = ((λ_ (𝟙_ (C × C))).inv ≫ (eR ⊗ₘ n) ≫ (α_ LR (SR ⊗ ER) _).hom ≫
          LR ◁ ((α_ SR ER _).hom ≫ SR ◁ ((crossing ER _).hom ≫ (α_ R _ ER).hom))) ≫
          LR ◁ (SR ◁ (R ◁ wordAppend K₀ A K₁ B K₂ ER) ≫ (α_ SR R _).inv ≫
            ev ▷ _ ≫ (λ_ _).hom) ≫ (α_ LR K₀ _).inv := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [create_inside, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            leftUnitor_naturality, rootInsert]
          monoidal
  rw [ringVertexWord]
  calc _ = (((λ_ (𝟙_ (C × C))).inv ≫ (eR ⊗ₘ n) ≫
        rootEdgeShuffle LR SR ER R K₀ A K₁ B K₂) ≫ ev ▷ _ ≫ (λ_ _).hom) ≫
        ((LR ⊗ K₀) ◁ ((bendWord A EA qA ⊗ₘ (𝟙 K₁ ⊗ₘ (bendWord B EB qB ⊗ₘ 𝟙 (K₂ ⊗ ER))))) ≫
          legsShuffle _ _ _ _ _ _ _ _ _ ≫ ((LR ⊗ K₀) ⊗ (A ⊗ EA)) ◁ ((λ_ _).hom ≫
            (qA ⊗ (K₁ ⊗ (B ⊗ EB))) ◁ (λ_ (qB ⊗ (K₂ ⊗ ER))).hom)) := by
        simp only [tensorHom_def, Category.assoc]
        monoidal
    _ = _ := by
        rw [hroot]
        simp only [bendWord, legsShuffle, legsBend, wordAppend, tensorHom_def]
        monoidal

end LatticeConjectures.Modular
