/-
Composites of open vertices.
-/
import Canon.Lemmas.LatticeConjectures.Modular.SheetedWord

/-!
# Composites of open vertices

An open vertex followed by an open vertex on its outputs is the open vertex of the two words side
by side, the outer one on the left, after the crossings that bring the factors of each side
together. Each corner carries both caps.

## Main definitions and results

* `LatticeConjectures.Modular.bodyShuffle`, `LatticeConjectures.Modular.vertexShuffle`: the
  crossings that merge two words of six sides.
* `LatticeConjectures.Modular.openVertex_comp`, `LatticeConjectures.Modular.openVertex_comp_capped`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q p' q' k k' R K₀ A K₁ B K₂ R' K₀' A' K₁' B' K₂' : C × C}

omit [BraidedCategory C] in
/-- A morphism slides past a cap beside it. -/
@[reassoc]
theorem whiskerLeft_cap {x y y' : C} (κ : x ⟶ 𝟙_ C) (f : y ⟶ y') :
    x ◁ f ≫ κ ▷ y' ≫ (λ_ y').hom = κ ▷ y ≫ (λ_ y).hom ≫ f := by
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- Reading off the first factor commutes with a change of the rest. -/
@[reassoc]
theorem split_whiskerLeft (p : C × C) (h : q ⟶ q') (a : C) :
    (tensor C).map (p ◁ h) ▷ a ≫ split p q' a =
      split p q a ≫ (tensor C).obj p ◁ (tensor C).map h ▷ a := by
  rw [← id_tensorHom, split_map, Functor.map_id, id_tensorHom]

/-- Capping the first factor commutes with a change of the rest. -/
@[reassoc]
theorem capFirst_whiskerLeft (κ : (tensor C).obj k ⟶ 𝟙_ C) (h : q ⟶ q') (a : C) :
    (tensor C).map (k ◁ h) ▷ a ≫ capFirst κ q' a =
      capFirst κ q a ≫ (tensor C).map h ▷ a := by
  rw [← id_tensorHom, capFirst_map, Functor.map_id, Category.id_comp]

/-- The passage of the first object commutes with a change of the rest. -/
@[reassoc]
theorem passFirst_whiskerLeft (p : C × C) (h : q ⟶ q') (a b : C) :
    (tensor C).map (p ◁ h) ▷ (a ⊗ b) ≫ passFirst p q' a b =
      passFirst p q a b ≫ ((tensor C).obj p ⊗ a) ◁ (tensor C).map h ▷ b := by
  rw [← id_tensorHom, passFirst_map, Functor.map_id, id_whiskerRight, id_tensorHom]

/-- Two words are capped at their first factors: the caps are paired. -/
@[reassoc]
theorem capFirst_interchange (κ : (tensor C).obj k ⟶ 𝟙_ C) (κ' : (tensor C).obj k' ⟶ 𝟙_ C)
    (q q' : C × C) (a : C) :
    split (k' ⊗ q') (k ⊗ q) a ≫ (tensor C).obj (k' ⊗ q') ◁ capFirst κ q a ≫
        capFirst κ' q' ((tensor C).obj q ⊗ a) =
      (tensor C).map (interchange k' q' k q) ▷ a ≫ capFirst (pairCap κ' κ) (q' ⊗ q) a ≫
        split q' q a := by
  have pair : ∀ y : C, pairCap κ' κ ▷ y ≫ (λ_ y).hom =
      split k' k y ≫ κ' ▷ _ ≫ (λ_ _).hom ≫ κ ▷ y ≫ (λ_ y).hom := fun y => by
    rw [pairCap, split, tensorHom_def]; monoidal
  symm
  calc
    _ = (tensor C).map (interchange k' q' k q) ▷ a ≫ split (k' ⊗ k) (q' ⊗ q) a ≫
        split k' k ((tensor C).obj (q' ⊗ q) ⊗ a) ≫
          (tensor C).obj k' ◁ (tensor C).obj k ◁ split q' q a ≫
            κ' ▷ _ ≫ (λ_ _).hom ≫ κ ▷ _ ≫ (λ_ _).hom := by
      simp only [capFirst, Category.assoc, pair, whiskerLeft_cap_assoc, whiskerLeft_cap]
    _ = split (k' ⊗ q') (k ⊗ q) a ≫ (tensor C).obj (k' ⊗ q') ◁ split k q a ≫ split k' q' _ ≫
        (κ' ▷ _ ≫ (λ_ _).hom) ≫
          (tensor C).obj q' ◁ (κ ▷ _ ≫ (λ_ _).hom) := by
      rw [split_interchange_assoc, Category.assoc, whiskerLeft_cap_assoc, pass_comp_cap]
    _ = _ := by
      simp only [capFirst, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        split_naturality_assoc, whiskerLeft_cap, whiskerLeft_cap_assoc]

/-- Two words pass the first of two objects. -/
@[reassoc]
theorem passFirst_interchange (p q p' q' : C × C) (a b : C) :
    split (p' ⊗ q') (p ⊗ q) (a ⊗ b) ≫ (tensor C).obj (p' ⊗ q') ◁ passFirst p q a b ≫
        passFirst p' q' ((tensor C).obj p ⊗ a) ((tensor C).obj q ⊗ b) =
      (tensor C).map (interchange p' q' p q) ▷ (a ⊗ b) ≫ passFirst (p' ⊗ p) (q' ⊗ q) a b ≫
        (split p' p a ⊗ₘ split q' q b) := by
  have tail : ∀ {z : C} (g : z ⟶ (tensor C).obj q' ⊗ ((tensor C).obj q ⊗ b)),
      (α_ _ a z).inv ≫ (split p' p a ⊗ₘ g) =
        (tensor C).obj (p' ⊗ p) ◁ (a ◁ g) ≫ split p' p _ ≫
          (tensor C).obj p' ◁ (α_ _ a _).inv ≫ (α_ _ _ _).inv := fun g => by
    rw [split, tensorHom_def', split]; monoidal
  symm
  calc
    _ = (tensor C).map (interchange p' q' p q) ▷ (a ⊗ b) ≫ split (p' ⊗ p) (q' ⊗ q) (a ⊗ b) ≫
        (tensor C).obj (p' ⊗ p) ◁ (split q' q (a ⊗ b) ≫
          (tensor C).obj q' ◁ pass q a b ≫ pass q' a _) ≫ split p' p _ ≫
          (tensor C).obj p' ◁ (α_ _ a _).inv ≫ (α_ _ _ _).inv := by
      rw [passFirst_eq]
      simp only [Category.assoc, tail]
      rw [← whiskerLeft_comp_assoc, pass_split]
    _ = split (p' ⊗ q') (p ⊗ q) (a ⊗ b) ≫ (tensor C).obj (p' ⊗ q') ◁ split p q (a ⊗ b) ≫
        split p' q' _ ≫ (tensor C).obj p' ◁ (pass q' ((tensor C).obj p) _ ≫
          (tensor C).obj p ◁ (tensor C).obj q' ◁ pass q a b ≫
          (tensor C).obj p ◁ pass q' a _ ≫ (α_ _ a _).inv) ≫ (α_ _ _ _).inv := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_naturality_assoc]
      rw [split_interchange_assoc, split_naturality_assoc]
    _ = _ := by
      rw [passFirst_eq, passFirst_eq, MonoidalCategory.whiskerLeft_comp (f := split p q (a ⊗ b)),
        Category.assoc, split_naturality_assoc, ← pass_naturality_right_assoc, pass_tensor q']
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_naturality_assoc]
      rw [← whiskerLeft_comp_assoc ((tensor C).obj p') (_ ◁ (α_ _ _ _).inv)
        (_ ◁ (α_ _ _ _).hom), ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Two words are capped at their last factors: the caps are paired. -/
@[reassoc]
theorem capLast_interchange (p p' : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C)
    (κ' : (tensor C).obj k' ⟶ 𝟙_ C) (a : C) :
    split (p' ⊗ k') (p ⊗ k) a ≫ (tensor C).obj (p' ⊗ k') ◁ capLast p κ a ≫
        capLast p' κ' ((tensor C).obj p ⊗ a) =
      (tensor C).map (interchange p' k' p k) ▷ a ≫ capLast (p' ⊗ p) (pairCap κ' κ) a ≫
        split p' p a := by
  symm
  calc
    _ = split (p' ⊗ k') (p ⊗ k) a ≫ (tensor C).obj (p' ⊗ k') ◁ split p k a ≫ split p' k' _ ≫
        (tensor C).obj p' ◁ (pass k' ((tensor C).obj p) _ ≫
          (tensor C).obj p ◁ (tensor C).obj k' ◁ capBehind κ a ≫
          (tensor C).obj p ◁ capBehind κ' a) := by
      rw [capLast_eq, capBehind_pairCap]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_naturality,
        split_naturality_assoc]
      rw [split_interchange_assoc, split_naturality_assoc]
    _ = _ := by
      rw [capLast_eq, capLast_eq, MonoidalCategory.whiskerLeft_comp (f := split p k a),
        Category.assoc, split_naturality_assoc, ← pass_naturality_right_assoc, ← capBehind_tensor]
      simp only [MonoidalCategory.whiskerLeft_comp, split_naturality_assoc]

/-- The crossings that merge two words of the five sides after the root, the outer word on the
left. -/
def bodyShuffle (K₀' A' K₁' B' K₂' K₀ A K₁ B K₂ : C × C) :
    (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))) ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⟶
      (K₀' ⊗ K₀) ⊗ ((A' ⊗ A) ⊗ ((K₁' ⊗ K₁) ⊗ ((B' ⊗ B) ⊗ (K₂' ⊗ K₂)))) :=
  interchange K₀' _ K₀ _ ≫ _ ◁ (interchange A' _ A _ ≫
    _ ◁ (interchange K₁' _ K₁ _ ≫ _ ◁ interchange B' K₂' B K₂))

/-- The crossings that merge two words of six sides, the outer word on the left: the root side of
the inner word moves to the front. -/
def vertexShuffle (R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂ : C × C) :
    (R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))))) ⊗ (R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) ⟶
      (R ⊗ R') ⊗ ((K₀' ⊗ K₀) ⊗ ((A' ⊗ A) ⊗ ((K₁' ⊗ K₁) ⊗ ((B' ⊗ B) ⊗ (K₂' ⊗ K₂))))) :=
  (shift (R' ⊗ _) R _).hom ≫
    R ◁ ((α_ R' _ _).hom ≫ R' ◁ bodyShuffle K₀' A' K₁' B' K₂' K₀ A K₁ B K₂) ≫ (α_ R R' _).inv

/-- Two bodies of open vertices are the body of the merged word. -/
@[reassoc]
theorem vertexBody_comp (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C)
    (κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C) (κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C) (a b : C) :
    split (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))) (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b) ≫
        _ ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫
          vertexBody κ₀' A' κ₁' B' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b) =
      (tensor C).map (bodyShuffle K₀' A' K₁' B' K₂' K₀ A K₁ B K₂) ▷ (a ⊗ b) ≫
        vertexBody (pairCap κ₀' κ₀) (A' ⊗ A) (pairCap κ₁' κ₁) (B' ⊗ B) (pairCap κ₂' κ₂) a b ≫
          (split A' A a ⊗ₘ split B' B b) := by
  have legs : split (K₁' ⊗ (B' ⊗ K₂')) (K₁ ⊗ (B ⊗ K₂)) b ≫
      _ ◁ (capFirst κ₁ _ b ≫ capLast B κ₂ b) ≫
        capFirst κ₁' _ ((tensor C).obj B ⊗ b) ≫ capLast B' κ₂' ((tensor C).obj B ⊗ b) =
      (tensor C).map (interchange K₁' _ K₁ _ ≫ _ ◁ interchange B' K₂' B K₂) ▷ b ≫
        capFirst (pairCap κ₁' κ₁) _ b ≫ capLast (B' ⊗ B) (pairCap κ₂' κ₂) b ≫
          split B' B b := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, capFirst_naturality_assoc,
      capFirst_interchange_assoc, capLast_interchange, Functor.map_comp,
      comp_whiskerRight_assoc, capFirst_whiskerLeft_assoc]
  have step : ∀ {q q' : C × C} (g : (tensor C).obj q ⊗ b ⟶ (tensor C).obj B ⊗ b),
      (tensor C).obj (A' ⊗ q') ◁ ((tensor C).obj A ⊗ a) ◁ g ≫
          passFirst A' q' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b) =
        passFirst A' q' ((tensor C).obj A ⊗ a) ((tensor C).obj q ⊗ b) ≫
          ((tensor C).obj A' ⊗ ((tensor C).obj A ⊗ a)) ◁ (tensor C).obj q' ◁ g := by
    intro q q' g
    rw [← id_tensorHom ((tensor C).obj A ⊗ a) g, passFirst_naturality,
      MonoidalCategory.whiskerLeft_id, id_tensorHom]
  rw [vertexBody, vertexBody, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, capFirst_naturality_assoc (f := _ ◁ _),
    capFirst_naturality_assoc (f := passFirst A _ a b), capFirst_interchange_assoc,
    reassoc_of% step, passFirst_interchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, legs]
  simp only [bodyShuffle, vertexBody, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
    ← id_tensorHom ((tensor C).obj _ ⊗ _), tensorHom_comp_tensorHom, Category.id_comp]

/-- An open vertex followed by an open vertex on its outputs is the open vertex of the merged
word. -/
theorem openVertex_comp (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (n' : 𝟙_ (C × C) ⟶ R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C)
    (κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C) (κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C) (a b : C) :
    openVertex n κ₀ κ₁ κ₂ a b ≫
        (tensor C).obj R ◁
          openVertex n' κ₀' κ₁' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b) =
      openVertex ((λ_ _).inv ≫ (n' ⊗ₘ n) ≫
          vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂)
          (pairCap κ₀' κ₀) (pairCap κ₁' κ₁) (pairCap κ₂' κ₂) a b ≫
        split R R' _ ≫
          (tensor C).obj R ◁ (tensor C).obj R' ◁ (split A' A a ⊗ₘ split B' B b) := by
  have outer : ∀ y : C, (tensor C).obj R ◁ create n' y =
      create n' ((tensor C).obj R ⊗ y) ≫ pass _ ((tensor C).obj R) y := fun y =>
    (create_pass n' _ y).symm
  calc
    _ = create n (a ⊗ b) ≫ split R _ (a ⊗ b) ≫ (tensor C).obj R ◁ create n' _ ≫
        (tensor C).obj R ◁ split R' _ _ ≫ (tensor C).obj R ◁ (tensor C).obj R' ◁
          (_ ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫
            vertexBody κ₀' A' κ₁' B' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b)) := by
      simp only [openVertex, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [← whiskerLeft_comp_assoc _ (vertexBody κ₀ A κ₁ B κ₂ a b), create_naturality,
        whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc _ _ (split R' _ _), split_naturality,
        whiskerLeft_comp_assoc]
    _ = create ((λ_ _).inv ≫ (n' ⊗ₘ n)) (a ⊗ b) ≫ split _ _ (a ⊗ b) ≫
        _ ◁ split R _ (a ⊗ b) ≫ pass _ ((tensor C).obj R) _ ≫
          (tensor C).obj R ◁ split R' _ _ ≫ (tensor C).obj R ◁ (tensor C).obj R' ◁
          (_ ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫
            vertexBody κ₀' A' κ₁' B' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b)) := by
      rw [outer, Category.assoc, create_naturality_assoc, create_naturality_assoc,
        create_create_assoc]
    _ = create ((λ_ _).inv ≫ (n' ⊗ₘ n)) (a ⊗ b) ≫
        (tensor C).map (shift _ R _).hom ▷ (a ⊗ b) ≫ split R _ (a ⊗ b) ≫
          (tensor C).obj R ◁ (tensor C).map (α_ R' _ _).hom ▷ (a ⊗ b) ≫
            (tensor C).obj R ◁ split R' _ (a ⊗ b) ≫
              (tensor C).obj R ◁ (tensor C).obj R' ◁ (split _ _ (a ⊗ b) ≫
                _ ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫
                  vertexBody κ₀' A' κ₁' B' κ₂' ((tensor C).obj A ⊗ a)
                    ((tensor C).obj B ⊗ b)) := by
      rw [← split_shift_assoc,
        ← whiskerLeft_comp_assoc ((tensor C).obj R) (split _ _ _) (split R' _ _), ← split_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = create ((λ_ _).inv ≫ (n' ⊗ₘ n) ≫ vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂)
          (a ⊗ b) ≫
        split (R ⊗ R') _ (a ⊗ b) ≫ split R R' _ ≫
          (tensor C).obj R ◁ (tensor C).obj R' ◁
            (vertexBody (pairCap κ₀' κ₀) (A' ⊗ A) (pairCap κ₁' κ₁) (B' ⊗ B) (pairCap κ₂' κ₂)
              a b ≫ (split A' A a ⊗ₘ split B' B b)) := by
      conv_rhs => rw [← Category.assoc (λ_ (𝟙_ (C × C))).inv, create_map]
      rw [vertexBody_comp]
      simp only [vertexShuffle, Functor.map_comp, comp_whiskerRight, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, split_assoc_inv_assoc, split_whiskerLeft_assoc]
      rw [← whiskerLeft_comp_assoc ((tensor C).obj R) ((tensor C).map (R' ◁ _) ▷ _),
        split_whiskerLeft]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [openVertex, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc, split_naturality_assoc]

omit [BraidedCategory C] in
/-- Two morphisms capped on their first outputs, one after the other, are their composite with the
caps nested. -/
@[reassoc]
theorem nested_caps {Z Z' X Y U V W : C} (f : X ⟶ U ⊗ Y) (g : Y ⟶ V ⊗ W) (e : Z ⊗ U ⟶ 𝟙_ C)
    (e' : Z' ⊗ V ⟶ 𝟙_ C) :
    (α_ Z' Z X).hom ≫ Z' ◁ (Z ◁ f ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫
        (Z' ◁ g ≫ (α_ _ _ _).inv ≫ e' ▷ _ ≫ (λ_ _).hom) =
      (Z' ⊗ Z) ◁ (f ≫ U ◁ g ≫ (α_ U V W).inv) ≫ (α_ _ _ _).inv ≫
        (((α_ Z' Z (U ⊗ V)).hom ≫ Z' ◁ ((α_ Z U V).inv ≫ e ▷ V ≫ (λ_ V).hom) ≫ e') ▷ W) ≫
          (λ_ W).hom := by
  calc
    _ = 𝟙 _ ⊗≫ Z' ◁ Z ◁ f ⊗≫ Z' ◁ (e ▷ Y ≫ 𝟙_ C ◁ g) ⊗≫ e' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Two open vertices whose root sides are capped: the caps on the root are nested, the inner one
inside. -/
theorem openVertex_comp_capped (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (n' : 𝟙_ (C × C) ⟶ R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C)
    (κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C) (κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C)
    {Z Z' : C} (e : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C) (e' : Z' ⊗ (tensor C).obj R' ⟶ 𝟙_ C)
    (a b : C) :
    (α_ Z' Z (a ⊗ b)).hom ≫
        Z' ◁ (Z ◁ openVertex n κ₀ κ₁ κ₂ a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫
        (Z' ◁ openVertex n' κ₀' κ₁' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b) ≫
          (α_ _ _ _).inv ≫ e' ▷ _ ≫ (λ_ _).hom) ≫
        ((α_ _ _ a).inv ⊗ₘ (α_ _ _ b).inv) =
      ((Z' ⊗ Z) ◁ openVertex ((λ_ _).inv ≫ (n' ⊗ₘ n) ≫
          vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂)
          (pairCap κ₀' κ₀) (pairCap κ₁' κ₁) (pairCap κ₂' κ₂) a b ≫
        (α_ _ _ _).inv ≫
          (((Z' ⊗ Z) ◁ δ (tensor C) R R' ≫ (α_ Z' Z _).hom ≫
            Z' ◁ ((α_ Z _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫ e') ▷ _) ≫ (λ_ _).hom) ≫
        (δ (tensor C) A' A ▷ a ⊗ₘ δ (tensor C) B' B ▷ b) := by
  have roots : ∀ {y y' : C} (f : y ⟶ y'),
      split R R' y ≫ (tensor C).obj R ◁ (tensor C).obj R' ◁ f ≫ (α_ _ _ y').inv =
        δ (tensor C) R R' ▷ y ≫ ((tensor C).obj R ⊗ (tensor C).obj R') ◁ f := fun f => by
    rw [split, associator_inv_naturality_right, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [nested_caps_assoc, reassoc_of% openVertex_comp, roots,
    MonoidalCategory.whiskerLeft_comp (g := _ ≫ _), MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom]
  simp only [split, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end LatticeConjectures.Modular
