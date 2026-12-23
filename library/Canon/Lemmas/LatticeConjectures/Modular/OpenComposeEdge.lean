/-
Composites of open edges with open vertices.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenCompose

/-!
# Open edges composed with open vertices

An open edge on the root of an open vertex gives the open vertex of the word in which the side is
lengthened and the two ends of the edge have joined the corners next to that side.

## Main results

* `LatticeConjectures.Modular.openEdge_comp_openVertex`: an edge on the root.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q r k k' L S E L' S' E' R K₀ A K₁ B K₂ : C × C}

/-- Capping the first of three factors does not depend on the bracket. -/
@[reassoc]
theorem capFirst_append (κ : (tensor C).obj k ⟶ 𝟙_ C) (q r : C × C) (a : C) :
    split (k ⊗ q) r a ≫ capFirst κ q ((tensor C).obj r ⊗ a) =
      (tensor C).map (α_ k q r).hom ▷ a ≫ capFirst κ (q ⊗ r) a ≫ split q r a := by
  simp only [capFirst, Category.assoc, ← whiskerLeft_cap, split_assoc_assoc]

/-- Capping two factors one after the other is capping their product by the paired cap. -/
@[reassoc]
theorem capFirst_pairCap (κ' : (tensor C).obj k' ⟶ 𝟙_ C) (κ : (tensor C).obj k ⟶ 𝟙_ C)
    (q : C × C) (a : C) :
    (tensor C).map (α_ k' k q).inv ▷ a ≫ capFirst (pairCap κ' κ) q a =
      capFirst κ' (k ⊗ q) a ≫ capFirst κ q a := by
  have pair : ∀ y : C, pairCap κ' κ ▷ y ≫ (λ_ y).hom =
      split k' k y ≫ κ' ▷ _ ≫ (λ_ _).hom ≫ κ ▷ y ≫ (λ_ y).hom := fun y => by
    rw [pairCap, split, tensorHom_def]; monoidal
  simp only [capFirst, Category.assoc, pair, split_assoc_inv_assoc, whiskerLeft_cap_assoc]

/-- Capping the first factor under a whisker commutes with a change of the rest. -/
@[reassoc]
theorem whiskerLeft_capFirst_whiskerLeft (z : C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (h : q ⟶ r)
    (a : C) :
    z ◁ (tensor C).map (k ◁ h) ▷ a ≫ z ◁ capFirst κ r a =
      z ◁ capFirst κ q a ≫ z ◁ (tensor C).map h ▷ a := by
  rw [← MonoidalCategory.whiskerLeft_comp, capFirst_whiskerLeft, MonoidalCategory.whiskerLeft_comp]

/-- Reading off the first factor under a whisker commutes with a change of the rest. -/
@[reassoc]
theorem whiskerLeft_split_whiskerLeft (z : C) (p : C × C) (h : q ⟶ r) (a : C) :
    z ◁ (tensor C).map (p ◁ h) ▷ a ≫ z ◁ split p r a =
      z ◁ split p q a ≫ z ◁ (tensor C).obj p ◁ (tensor C).map h ▷ a := by
  rw [← MonoidalCategory.whiskerLeft_comp, split_whiskerLeft, MonoidalCategory.whiskerLeft_comp]

/-- A cap at the front crosses the factor behind it. -/
@[reassoc]
theorem split_comp_capFirst (κ : (tensor C).obj k ⟶ 𝟙_ C) (q r : C × C) (a : C) :
    split q (k ⊗ r) a ≫ (tensor C).obj q ◁ capFirst κ r a =
      (tensor C).map (shift q k r).hom ▷ a ≫ capFirst κ (q ⊗ r) a ≫ split q r a := by
  simp only [capFirst, Category.assoc, ← whiskerLeft_cap, split_shift_assoc]
  rw [pass_comp_cap, ← MonoidalCategory.whiskerLeft_comp]

/-- Passing the first object does not depend on the bracket of three factors. -/
@[reassoc]
theorem passFirst_append (p q r : C × C) (a b : C) :
    split (p ⊗ q) r (a ⊗ b) ≫ (tensor C).obj (p ⊗ q) ◁ pass r a b ≫
        passFirst p q a ((tensor C).obj r ⊗ b) =
      (tensor C).map (α_ p q r).hom ▷ (a ⊗ b) ≫ passFirst p (q ⊗ r) a b ≫
        _ ◁ split q r b := by
  rw [passFirst_eq, passFirst_eq, split_naturality_assoc, Category.assoc, Category.assoc,
    ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc _ (pass (q ⊗ r) a b), pass_split]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_assoc_assoc]

/-- Capping the last two factors one after the other is capping their product by the paired
cap. -/
@[reassoc]
theorem capLast_append (p : C × C) (κ' : (tensor C).obj k' ⟶ 𝟙_ C)
    (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) :
    split (p ⊗ k') k a ≫ (tensor C).obj (p ⊗ k') ◁ capBehind κ a ≫ capLast p κ' a =
      (tensor C).map (α_ p k' k).hom ▷ a ≫ capLast p (pairCap κ' κ) a := by
  rw [capLast_eq, capLast_eq, capBehind_pairCap, split_naturality_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, split_assoc_assoc]

/-- A word in front of the passing of an object joins the first factor. -/
@[reassoc]
theorem passFirst_assoc (p s q : C × C) (a b : C) :
    split p (s ⊗ q) (a ⊗ b) ≫ (tensor C).obj p ◁ passFirst s q a b ≫ (α_ _ _ _).inv =
      (tensor C).map (α_ p s q).inv ▷ (a ⊗ b) ≫ passFirst (p ⊗ s) q a b ≫
        split p s a ▷ _ := by
  have right : ∀ z : C, (α_ ((tensor C).obj (p ⊗ s)) a z).inv ≫ split p s a ▷ z =
      split p s (a ⊗ z) ≫ (tensor C).obj p ◁ (α_ _ a z).inv ≫ (α_ _ _ z).inv := fun z => by
    rw [split, split]; monoidal
  rw [passFirst_eq, passFirst_eq]
  simp only [Category.assoc, right, MonoidalCategory.whiskerLeft_comp, split_naturality_assoc,
    split_assoc_inv_assoc]

/-- A word in front of a capped last factor joins the first factor. -/
@[reassoc]
theorem capLast_assoc (p s : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) :
    split p (s ⊗ k) a ≫ (tensor C).obj p ◁ capLast s κ a =
      (tensor C).map (α_ p s k).inv ▷ a ≫ capLast (p ⊗ s) κ a ≫ split p s a := by
  simp only [capLast_eq, Category.assoc, MonoidalCategory.whiskerLeft_comp, split_naturality,
    split_assoc_inv_assoc]

/-- A front cap on the first object is a front cap on both objects. -/
@[reassoc]
theorem passFirst_comp_capFirst (κ : (tensor C).obj k ⟶ 𝟙_ C) (q r : C × C) (a b : C) :
    passFirst (k ⊗ q) r a b ≫ capFirst κ q a ▷ _ =
      (tensor C).map (α_ k q r).hom ▷ (a ⊗ b) ≫ capFirst κ (q ⊗ r) (a ⊗ b) ≫
        passFirst q r a b := by
  have beside : ∀ z : C, (α_ _ a z).inv ≫ capFirst κ q a ▷ z =
      capFirst κ q (a ⊗ z) ≫ (α_ _ a z).inv := fun z => by
    rw [capFirst, capFirst, split, split]; monoidal
  rw [passFirst_eq, passFirst_eq, Category.assoc, Category.assoc, beside,
    capFirst_naturality_assoc, capFirst_append_assoc]

/-- A last cap on the first object is a first cap on the second. -/
@[reassoc]
theorem passFirst_comp_capLast (κ : (tensor C).obj k ⟶ 𝟙_ C) (s r : C × C) (a b : C) :
    passFirst (s ⊗ k) r a b ≫ capLast s κ a ▷ _ =
      (tensor C).map (α_ s k r).hom ▷ (a ⊗ b) ≫ passFirst s (k ⊗ r) a b ≫
        _ ◁ capFirst κ r b := by
  have beside : ∀ z : C, (α_ _ a z).inv ≫ capLast s κ a ▷ z =
      split s k (a ⊗ z) ≫ (tensor C).obj s ◁ (pass k a z ≫ a ◁ (κ ▷ z ≫ (λ_ z).hom)) ≫
        (α_ _ a z).inv := fun z => by
    rw [capLast, split, split, pass]; monoidal
  rw [passFirst_eq, passFirst_eq]
  simp only [Category.assoc]
  rw [beside, ← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc _ (pass (k ⊗ r) a b), capFirst,
    MonoidalCategory.whiskerLeft_comp a (split k r b), ← Category.assoc (pass (k ⊗ r) a b),
    pass_split]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_naturality_assoc,
    split_assoc_assoc]

/-- The word after the root side with one more factor at its end. -/
def wordAppend (K₀ A K₁ B K₂ k : C × C) :
    (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ k ⟶ K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ (K₂ ⊗ k)))) :=
  (α_ K₀ _ k).hom ≫ K₀ ◁ ((α_ A _ k).hom ≫ A ◁ ((α_ K₁ _ k).hom ≫ K₁ ◁ (α_ B K₂ k).hom))

/-- A cap behind both objects of a vertex joins the last corner. -/
@[reassoc]
theorem vertexBody_append (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a b : C) :
    split _ k (a ⊗ b) ≫
        (tensor C).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ◁ capBehind κ (a ⊗ b) ≫
          vertexBody κ₀ A κ₁ B κ₂ a b =
      (tensor C).map (wordAppend K₀ A K₁ B K₂ k) ▷ (a ⊗ b) ≫
        vertexBody κ₀ A κ₁ B (pairCap κ₂ κ) a b := by
  rw [vertexBody, capFirst_naturality_assoc, capFirst_append_assoc, capBehind_tensor,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← id_tensorHom a, passFirst_naturality_assoc, MonoidalCategory.whiskerLeft_id,
    id_tensorHom, passFirst_append_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, capFirst_naturality_assoc,
    capFirst_append_assoc, capLast_append]
  simp only [wordAppend, vertexBody, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
    whiskerLeft_capFirst_whiskerLeft_assoc]

/-- The crossings for an edge on the root of a vertex. -/
def rootEdgeShuffle (L S E R K₀ A K₁ B K₂ : C × C) :
    (L ⊗ (S ⊗ E)) ⊗ (R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) ⟶
      (S ⊗ R) ⊗ ((L ⊗ K₀) ⊗ (A ⊗ (K₁ ⊗ (B ⊗ (K₂ ⊗ E))))) :=
  (α_ L _ _).hom ≫
    L ◁ ((α_ S E _).hom ≫
      S ◁ ((crossing E _).hom ≫ (α_ R _ E).hom ≫ R ◁ wordAppend K₀ A K₁ B K₂ E) ≫
        (α_ S R _).inv) ≫
    (shift (S ⊗ R) L _).inv ≫ (S ⊗ R) ◁ (α_ L K₀ _).inv

/-- An open edge on the root of an open vertex gives the open vertex of the lengthened word. -/
theorem openEdge_comp_openVertex (e : 𝟙_ (C × C) ⟶ L ⊗ (S ⊗ E))
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κL : (tensor C).obj L ⟶ 𝟙_ C) (κR : (tensor C).obj E ⟶ 𝟙_ C)
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    openEdge e κL κR (a ⊗ b) ≫ (tensor C).obj S ◁ openVertex n κ₀ κ₁ κ₂ a b =
      openVertex ((λ_ _).inv ≫ (e ⊗ₘ n) ≫ rootEdgeShuffle L S E R K₀ A K₁ B K₂)
          (pairCap κL κ₀) κ₁ (pairCap κ₂ κR) a b ≫ split S R _ := by
  have front : ∀ {t : C × C} (z : C),
      capFirst κL ((S ⊗ R) ⊗ t) z ≫ split (S ⊗ R) t z =
        (tensor C).map (shift (S ⊗ R) L t).inv ▷ z ≫ split (S ⊗ R) (L ⊗ t) z ≫
          (tensor C).obj (S ⊗ R) ◁ capFirst κL t z := by
    intro t z
    rw [split_comp_capFirst, ← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Functor.map_id, id_whiskerRight, Category.id_comp]
  calc
    _ = create e (a ⊗ b) ≫ (tensor C).obj (L ⊗ (S ⊗ E)) ◁ create n (a ⊗ b) ≫
        capFirst κL _ _ ≫ split S E _ ≫ (tensor C).obj S ◁
          (pass E _ (a ⊗ b) ≫ _ ◁ capBehind κR (a ⊗ b) ≫ split R _ (a ⊗ b) ≫
            (tensor C).obj R ◁ vertexBody κ₀ A κ₁ B κ₂ a b) := by
      rw [openEdge, openVertex, Category.assoc, Category.assoc, capLast_eq, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← reassoc_of% capBehind_tensor κR,
        ← capBehind_naturality_assoc, MonoidalCategory.whiskerLeft_comp,
        ← split_naturality_assoc, ← capFirst_naturality_assoc]
    _ = create ((λ_ _).inv ≫ (e ⊗ₘ n)) (a ⊗ b) ≫
        (tensor C).map (α_ L _ _).hom ▷ (a ⊗ b) ≫ capFirst κL _ (a ⊗ b) ≫
          (tensor C).map (α_ S E _).hom ▷ (a ⊗ b) ≫ split S _ (a ⊗ b) ≫
            (tensor C).obj S ◁ (split E _ (a ⊗ b) ≫ pass E _ (a ⊗ b) ≫
              split R _ ((tensor C).obj E ⊗ (a ⊗ b)) ≫
              (tensor C).obj R ◁ (_ ◁ capBehind κR (a ⊗ b) ≫
                vertexBody κ₀ A κ₁ B κ₂ a b)) := by
      rw [create_create_assoc, capFirst_append_assoc, ← split_assoc_assoc,
        split_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp ((tensor C).obj R)]
      simp only [MonoidalCategory.whiskerLeft_comp]
    _ = create ((λ_ _).inv ≫ (e ⊗ₘ n)) (a ⊗ b) ≫
        (tensor C).map ((α_ L _ _).hom ≫ L ◁ ((α_ S E _).hom ≫
          S ◁ ((crossing E _).hom ≫ (α_ R _ E).hom ≫ R ◁ wordAppend K₀ A K₁ B K₂ E))) ▷
          (a ⊗ b) ≫
        capFirst κL _ (a ⊗ b) ≫ split S _ (a ⊗ b) ≫
          (tensor C).obj S ◁ split R _ (a ⊗ b) ≫ (tensor C).obj S ◁ (tensor C).obj R ◁
            vertexBody κ₀ A κ₁ B (pairCap κ₂ κR) a b := by
      rw [← split_crossing_assoc, ← split_assoc_assoc,
        ← MonoidalCategory.whiskerLeft_comp ((tensor C).obj R) (split _ E _), vertexBody_append,
        MonoidalCategory.whiskerLeft_comp, ← split_whiskerLeft_assoc]
      simp only [Functor.map_comp, comp_whiskerRight, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, capFirst_whiskerLeft_assoc, split_whiskerLeft_assoc,
        whiskerLeft_split_whiskerLeft_assoc]
    _ = _ := by
      conv_rhs => rw [← Category.assoc (λ_ (𝟙_ (C × C))).inv, openVertex, create_map]
      rw [← split_assoc_inv_assoc]
      simp only [rootEdgeShuffle, vertexBody, Functor.map_comp, comp_whiskerRight, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, capFirst_whiskerLeft_assoc, split_whiskerLeft_assoc]
      rw [← whiskerLeft_comp_assoc ((tensor C).obj (S ⊗ R)) ((tensor C).map (α_ L K₀ _).inv ▷ _),
        capFirst_pairCap, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% front]
      simp only [← split_naturality, ← split_naturality_assoc, capFirst_whiskerLeft_assoc]

end LatticeConjectures.Modular
