/-
Moving sheeted words past each other beside an object.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex

/-!
# Sheeted words beside an object

How reading off the factors of a sheeted word (`split`), creating a word (`create`) and capping
a word behind an object (`capBehind`) behave under reassociation and crossing of words.

## Main definitions and results

* `LatticeConjectures.Modular.pass`: a word passes the first of two objects.
* `LatticeConjectures.Modular.shift`, `LatticeConjectures.Modular.interchange`: the crossings
  that move words past each other.
* `split_assoc`, `split_shift`, `split_interchange`, `create_create`, `create_pass`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q r s k k' : C × C}

/-- A sheeted word passes the first of two objects. -/
def pass (p : C × C) (y a : C) : (tensor C).obj p ⊗ (y ⊗ a) ⟶ y ⊗ ((tensor C).obj p ⊗ a) :=
  (α_ _ y a).inv ≫ (half p y).hom ▷ a ≫ (α_ y _ a).hom

/-- A word passes an object and is capped behind it. -/
def capBehind (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) : (tensor C).obj k ⊗ a ⟶ a :=
  (half k a).hom ≫ a ◁ κ ≫ (ρ_ a).hom

/-- Two caps side by side. -/
def pairCap (κ' : (tensor C).obj k' ⟶ 𝟙_ C) (κ : (tensor C).obj k ⟶ 𝟙_ C) :
    (tensor C).obj (k' ⊗ k) ⟶ 𝟙_ C :=
  δ (tensor C) k' k ≫ (κ' ⊗ₘ κ) ≫ (λ_ _).hom

/-- The first of three words crosses the second. -/
def shift (p q r : C × C) : p ⊗ (q ⊗ r) ≅ q ⊗ (p ⊗ r) :=
  (α_ p q r).symm ≪≫ whiskerRightIso (crossing p q) r ≪≫ α_ q p r

/-- The middle two of four words cross. -/
def interchange (p q r s : C × C) : (p ⊗ q) ⊗ (r ⊗ s) ⟶ (p ⊗ r) ⊗ (q ⊗ s) :=
  (α_ p q _).hom ≫ p ◁ (shift q r s).hom ≫ (α_ p r _).inv

/-- The cap behind the object is read off by splitting the word. -/
theorem capLast_eq (p : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) :
    capLast p κ a = split p k a ≫ (tensor C).obj p ◁ capBehind κ a :=
  rfl

/-- Passing the first of two objects is read off by splitting the word. -/
theorem passFirst_eq (p q : C × C) (a b : C) :
    passFirst p q a b = split p q (a ⊗ b) ≫ (tensor C).obj p ◁ pass q a b ≫ (α_ _ a _).inv :=
  rfl

/-- Passing is natural in the object that is passed. -/
@[reassoc]
theorem pass_naturality_left (p : C × C) {y y' : C} (f : y ⟶ y') (a : C) :
    (tensor C).obj p ◁ f ▷ a ≫ pass p y' a = pass p y a ≫ f ▷ ((tensor C).obj p ⊗ a) := by
  rw [pass, pass, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    half_naturality, comp_whiskerRight_assoc, Category.assoc, Category.assoc,
    associator_naturality_left]

/-- Passing is natural in the object that stays on the right. -/
@[reassoc]
theorem pass_naturality_right (p : C × C) (y : C) {a a' : C} (g : a ⟶ a') :
    (tensor C).obj p ◁ y ◁ g ≫ pass p y a' = pass p y a ≫ y ◁ (tensor C).obj p ◁ g := by
  rw [pass, pass, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    Category.assoc, Category.assoc, associator_naturality_right]

/-- Passing a product passes its factors one after another. -/
theorem pass_tensor (p : C × C) (y z a : C) :
    pass p (y ⊗ z) a = (tensor C).obj p ◁ (α_ y z a).hom ≫ pass p y (z ⊗ a) ≫
      y ◁ pass p z a ≫ (α_ y z _).inv := by
  rw [pass, half_tensor, pass, pass]
  monoidal

/-- A word of two factors passes as its two factors do. -/
@[reassoc]
theorem half_δ (p q : C × C) (a : C) :
    (half (p ⊗ q) a).hom ≫ a ◁ δ (tensor C) p q =
      δ (tensor C) p q ▷ a ≫ (α_ _ _ a).hom ≫ (tensor C).obj p ◁ (half q a).hom ≫
        (α_ _ a _).inv ≫ (half p a).hom ▷ (tensor C).obj q ≫ (α_ a _ _).hom := by
  rw [← cancel_epi (μ (tensor C) p q ▷ a), half_μ_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.μ_δ, whiskerLeft_id, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ,
    id_whiskerRight, Category.id_comp, Category.comp_id]

/-- A word of two factors passes as its two factors do. -/
@[reassoc]
theorem pass_split (p q : C × C) (y a : C) :
    pass (p ⊗ q) y a ≫ y ◁ split p q a =
      split p q (y ⊗ a) ≫ (tensor C).obj p ◁ pass q y a ≫ pass p y ((tensor C).obj q ⊗ a) := by
  calc
    _ = (α_ _ y a).inv ≫ ((half (p ⊗ q) y).hom ≫ y ◁ δ (tensor C) p q) ▷ a ⊗≫ 𝟙 _ := by
      rw [pass, split]; monoidal
    _ = _ := by rw [half_δ, split, pass, pass]; monoidal

/-- A passed object that is then capped is capped at once. -/
@[reassoc]
theorem pass_comp_cap (q : C × C) {y : C} (κ : y ⟶ 𝟙_ C) (a : C) :
    pass q y a ≫ κ ▷ _ ≫ (λ_ _).hom = (tensor C).obj q ◁ (κ ▷ a ≫ (λ_ a).hom) := by
  rw [← pass_naturality_left_assoc, pass, half_unit]
  monoidal

/-- Capping behind an object is natural in the object. -/
@[reassoc]
theorem capBehind_naturality (κ : (tensor C).obj k ⟶ 𝟙_ C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj k ◁ f ≫ capBehind κ a' = capBehind κ a ≫ f := by
  rw [capBehind, capBehind, half_naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, Category.assoc, Category.assoc]

/-- Capping behind a product is passing the first factor and capping behind the second. -/
theorem capBehind_tensor (κ : (tensor C).obj k ⟶ 𝟙_ C) (y a : C) :
    capBehind κ (y ⊗ a) = pass k y a ≫ y ◁ capBehind κ a := by
  rw [capBehind, capBehind, half_tensor, pass]
  monoidal

/-- Two caps behind an object, the inner one first. -/
theorem capBehind_pairCap (κ' : (tensor C).obj k' ⟶ 𝟙_ C) (κ : (tensor C).obj k ⟶ 𝟙_ C)
    (a : C) :
    capBehind (pairCap κ' κ) a =
      split k' k a ≫ (tensor C).obj k' ◁ capBehind κ a ≫ capBehind κ' a := by
  rw [capBehind, pairCap, MonoidalCategory.whiskerLeft_comp, Category.assoc, half_δ_assoc, split,
    capBehind, capBehind]
  simp only [Category.assoc]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ (tensor C).obj k' ◁ (half k a).hom ⊗≫
        ((half k' a).hom ▷ (tensor C).obj k ≫ (a ⊗ (tensor C).obj k') ◁ κ) ⊗≫
          a ◁ κ' ⊗≫ 𝟙 _ := by
      rw [tensorHom_def' κ' κ]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Reading off three factors does not depend on the bracket. -/
@[reassoc]
theorem split_assoc (p q r : C × C) (a : C) :
    (tensor C).map (α_ p q r).hom ▷ a ≫ split p (q ⊗ r) a ≫
        (tensor C).obj p ◁ split q r a =
      split (p ⊗ q) r a ≫ split p q ((tensor C).obj r ⊗ a) := by
  calc
    _ = ((tensor C).map (α_ p q r).hom ≫ δ (tensor C) p (q ⊗ r) ≫
        (tensor C).obj p ◁ δ (tensor C) q r) ▷ a ⊗≫ 𝟙 _ := by
      rw [split, split]; monoidal
    _ = _ := by rw [← Functor.OplaxMonoidal.associativity, split, split]; monoidal

/-- Reading off three factors does not depend on the bracket. -/
@[reassoc]
theorem split_assoc_inv (p q r : C × C) (a : C) :
    (tensor C).map (α_ p q r).inv ▷ a ≫ split (p ⊗ q) r a ≫
        split p q ((tensor C).obj r ⊗ a) =
      split p (q ⊗ r) a ≫ (tensor C).obj p ◁ split q r a := by
  rw [← split_assoc, ← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, id_whiskerRight, Category.id_comp]

/-- Crossing two words is passing the first by the second. -/
@[reassoc]
theorem split_crossing (p q : C × C) (a : C) :
    (tensor C).map (crossing p q).hom ▷ a ≫ split q p a =
      split p q a ≫ pass p ((tensor C).obj q) a := by
  rw [← cancel_epi (μ (tensor C) p q ▷ a), ← comp_whiskerRight_assoc, μ_map_crossing,
    comp_whiskerRight_assoc, split, ← comp_whiskerRight_assoc (μ (tensor C) q p),
    Functor.Monoidal.μ_δ, split, Category.assoc, ← comp_whiskerRight_assoc (μ (tensor C) p q),
    Functor.Monoidal.μ_δ, pass]
  monoidal

/-- The first of three words crosses the second beside an object. -/
@[reassoc]
theorem split_shift (p q r : C × C) (a : C) :
    (tensor C).map (shift p q r).hom ▷ a ≫ split q (p ⊗ r) a ≫
        (tensor C).obj q ◁ split p r a =
      split p (q ⊗ r) a ≫ (tensor C).obj p ◁ split q r a ≫
        pass p ((tensor C).obj q) ((tensor C).obj r ⊗ a) := by
  simp only [shift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.map_comp,
    comp_whiskerRight, Category.assoc]
  rw [split_assoc, ← tensorHom_id _ r, split_map_assoc, Functor.map_id, id_whiskerRight,
    tensorHom_id, split_crossing, split_assoc_inv_assoc]

/-- The middle two of four words cross beside an object. -/
@[reassoc]
theorem split_interchange (p q r s : C × C) (a : C) :
    (tensor C).map (interchange p q r s) ▷ a ≫ split (p ⊗ r) (q ⊗ s) a ≫
        split p r ((tensor C).obj (q ⊗ s) ⊗ a) ≫
          (tensor C).obj p ◁ (tensor C).obj r ◁ split q s a =
      split (p ⊗ q) (r ⊗ s) a ≫ (tensor C).obj (p ⊗ q) ◁ split r s a ≫ split p q _ ≫
        (tensor C).obj p ◁ pass q ((tensor C).obj r) ((tensor C).obj s ⊗ a) := by
  simp only [interchange, Functor.map_comp, comp_whiskerRight, Category.assoc]
  rw [split_assoc_inv_assoc, ← id_tensorHom p, split_map_assoc, Functor.map_id, id_tensorHom]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [split_shift, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    split_assoc_assoc, split_naturality_assoc]

/-- Two words created one beside the other. -/
@[reassoc]
theorem create_create (n : 𝟙_ (C × C) ⟶ p) (n' : 𝟙_ (C × C) ⟶ q) (a : C) :
    create n a ≫ (tensor C).obj p ◁ create n' a =
      create ((λ_ _).inv ≫ (n ⊗ₘ n')) a ≫ split p q a := by
  symm
  calc
    _ = create (λ_ _).inv a ≫ split (𝟙_ _) (𝟙_ _) a ≫
        ((tensor C).map n ⊗ₘ ((tensor C).map n' ▷ a)) := by
      rw [create_map, Category.assoc, split_map]
    _ = (λ_ a).inv ≫ (ε (tensor C) ≫ (tensor C).map (λ_ (𝟙_ (C × C))).inv ≫
        δ (tensor C) _ _) ▷ a ≫ (α_ _ _ a).hom ≫
          ((tensor C).map n ⊗ₘ ((tensor C).map n' ▷ a)) := by
      rw [create, split]; simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ a).inv ≫ ((λ_ _).inv ≫ (ε (tensor C) ⊗ₘ ε (tensor C))) ▷ a ≫ (α_ _ _ a).hom ≫
          ((tensor C).map n ⊗ₘ ((tensor C).map n' ▷ a)) := by
      congr 3
      rw [Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id, leftUnitor_inv_naturality_assoc,
        tensorHom_def']
    _ = _ := by
      rw [comp_whiskerRight_assoc, ← tensorHom_id (ε (tensor C) ⊗ₘ ε (tensor C)),
        associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_id, ← comp_whiskerRight,
        tensorHom_def, create, create]
      monoidal

/-- A created word passes an object as if created behind it. -/
@[reassoc]
theorem create_pass (n : 𝟙_ (C × C) ⟶ q) (y a : C) :
    create n (y ⊗ a) ≫ pass q y a = y ◁ create n a := by
  calc
    _ = (λ_ _).inv ≫ (α_ _ y a).inv ≫
        ((ε (tensor C) ▷ y ≫ (tensor C).map n ▷ y) ≫ (half q y).hom) ▷ a ≫ (α_ y _ a).hom := by
      rw [create, pass]; monoidal
    _ = _ := by
      rw [Category.assoc, half_naturality_left, reassoc_of% half_tensorUnit (C := C) y, create]
      monoidal

end LatticeConjectures.Modular
