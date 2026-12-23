/-
Open vertices and open edges made from sheeted words.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Sheeted

/-!
# Open vertices and open edges

A morphism `n` from the empty sheeted word to the word `R K₀ A K₁ B K₂` of the six sides of a
hexagon, together with caps on the three corners, gives for any two objects a morphism
`a ⊗ b ⟶ R ⊗ ((A ⊗ a) ⊗ (B ⊗ b))`: the word is created at the left, the corner `K₀` is capped,
what follows `A` passes `a` by the half-braiding, `K₁` is capped, `K₂` passes `b` and is capped.
A word `L S R'` gives in the same way an open edge `a ⟶ S ⊗ a`.  Both are natural.

## Main definitions and results

* `LatticeConjectures.Modular.openVertex`, `LatticeConjectures.Modular.openEdge`.
* `openVertex_naturality`, `openEdge_naturality`: naturality in the objects on the legs.
* `openVertex_map`: a change of the word.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q k L S R R' K₀ A K₁ B K₂ : C × C}

/-- A sheeted word is created at the left of an object. -/
def create (n : 𝟙_ (C × C) ⟶ q) (a : C) : a ⟶ (tensor C).obj q ⊗ a :=
  (λ_ a).inv ≫ (ε (tensor C) ≫ (tensor C).map n) ▷ a

/-- A word beside an object is read as its first factor and the rest. -/
def split (p q : C × C) (a : C) :
    (tensor C).obj (p ⊗ q) ⊗ a ⟶ (tensor C).obj p ⊗ ((tensor C).obj q ⊗ a) :=
  δ (tensor C) p q ▷ a ≫ (α_ _ _ a).hom

/-- The first factor of a word is capped. -/
def capFirst (κ : (tensor C).obj k ⟶ 𝟙_ C) (q : C × C) (a : C) :
    (tensor C).obj (k ⊗ q) ⊗ a ⟶ (tensor C).obj q ⊗ a :=
  split k q a ≫ κ ▷ _ ≫ (λ_ _).hom

/-- The last factor of a word passes an object and is capped. -/
def capLast (p : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) :
    (tensor C).obj (p ⊗ k) ⊗ a ⟶ (tensor C).obj p ⊗ a :=
  split p k a ≫ (tensor C).obj p ◁ ((half k a).hom ≫ a ◁ κ ≫ (ρ_ a).hom)

/-- The rest of a word passes the first of two objects. -/
def passFirst (p q : C × C) (a b : C) :
    (tensor C).obj (p ⊗ q) ⊗ (a ⊗ b) ⟶
      ((tensor C).obj p ⊗ a) ⊗ ((tensor C).obj q ⊗ b) :=
  split p q (a ⊗ b) ≫
    (tensor C).obj p ◁ ((α_ _ a b).inv ≫ (half q a).hom ▷ b ≫ (α_ a _ b).hom) ≫ (α_ _ a _).inv

/-- The part of an open vertex after its root side: three caps and two passages. -/
def vertexBody (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (A : C × C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (B : C × C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    (tensor C).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ (a ⊗ b) ⟶
      ((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b) :=
  capFirst κ₀ _ (a ⊗ b) ≫ passFirst A _ a b ≫ _ ◁ (capFirst κ₁ _ b ≫ capLast B κ₂ b)

/-- The open vertex of a word `R K₀ A K₁ B K₂` with caps on the corners. -/
def openVertex (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    a ⊗ b ⟶ (tensor C).obj R ⊗ (((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b)) :=
  create n (a ⊗ b) ≫ split R _ (a ⊗ b) ≫ (tensor C).obj R ◁ vertexBody κ₀ A κ₁ B κ₂ a b

/-- The open edge of a word `L S R'` with caps on its two ends. -/
def openEdge (n : 𝟙_ (C × C) ⟶ L ⊗ (S ⊗ R')) (κL : (tensor C).obj L ⟶ 𝟙_ C)
    (κR : (tensor C).obj R' ⟶ 𝟙_ C) (a : C) : a ⟶ (tensor C).obj S ⊗ a :=
  create n a ≫ capFirst κL _ a ≫ capLast S κR a

/-- Creation is natural in the object beside the word. -/
@[reassoc]
theorem create_naturality (n : 𝟙_ (C × C) ⟶ q) {a a' : C} (f : a ⟶ a') :
    f ≫ create n a' = create n a ≫ (tensor C).obj q ◁ f := by
  rw [create, create, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- Reading off the first factor is natural in the object beside the word. -/
@[reassoc]
theorem split_naturality (p q : C × C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj (p ⊗ q) ◁ f ≫ split p q a' =
      split p q a ≫ (tensor C).obj p ◁ (tensor C).obj q ◁ f := by
  rw [split, split, whisker_exchange_assoc, Category.assoc, associator_naturality_right]

/-- Capping the first factor is natural in the object beside the word. -/
@[reassoc]
theorem capFirst_naturality (κ : (tensor C).obj k ⟶ 𝟙_ C) (q : C × C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj (k ⊗ q) ◁ f ≫ capFirst κ q a' =
      capFirst κ q a ≫ (tensor C).obj q ◁ f := by
  rw [capFirst, capFirst, split_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

/-- Capping the last factor is natural in the object beside the word. -/
@[reassoc]
theorem capLast_naturality (p : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj (p ⊗ k) ◁ f ≫ capLast p κ a' = capLast p κ a ≫ (tensor C).obj p ◁ f := by
  rw [capLast, capLast, split_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp,
    half_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- The passage of the first object is natural in both objects. -/
@[reassoc]
theorem passFirst_naturality (p q : C × C) {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') :
    (tensor C).obj (p ⊗ q) ◁ (f ⊗ₘ g) ≫ passFirst p q a' b' =
      passFirst p q a b ≫ (((tensor C).obj p ◁ f) ⊗ₘ ((tensor C).obj q ◁ g)) := by
  rw [passFirst, passFirst, split_naturality_assoc, Category.assoc, Category.assoc]
  congr 1
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (tensor C).obj p ◁ (((tensor C).obj q ◁ f ≫ (half q a').hom) ▷ b) ⊗≫
        ((tensor C).obj p ⊗ a' ⊗ (tensor C).obj q) ◁ g ⊗≫ 𝟙 _ := by
      rw [comp_whiskerRight]
      calc
        _ = 𝟙 _ ⊗≫ (tensor C).obj p ◁ (tensor C).obj q ◁ f ▷ b ⊗≫
            (tensor C).obj p ◁ (((tensor C).obj q ⊗ a') ◁ g ≫ (half q a').hom ▷ b') ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [half_naturality]; monoidal

/-- The body of an open vertex is natural in both objects. -/
@[reassoc]
theorem vertexBody_naturality (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a a' b b' : C}
    (f : a ⟶ a') (g : b ⟶ b') :
    (tensor C).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ◁ (f ⊗ₘ g) ≫ vertexBody κ₀ A κ₁ B κ₂ a' b' =
      vertexBody κ₀ A κ₁ B κ₂ a b ≫
        (((tensor C).obj A ◁ f) ⊗ₘ ((tensor C).obj B ◁ g)) := by
  rw [vertexBody, vertexBody, capFirst_naturality_assoc, passFirst_naturality_assoc]
  simp only [Category.assoc, ← id_tensorHom _ (_ ≫ _), tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]
  rw [capFirst_naturality_assoc, capLast_naturality]

/-- An open vertex is natural in the objects on its two legs. -/
@[reassoc]
theorem openVertex_naturality (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') :
    (f ⊗ₘ g) ≫ openVertex n κ₀ κ₁ κ₂ a' b' =
      openVertex n κ₀ κ₁ κ₂ a b ≫
        (tensor C).obj R ◁ (((tensor C).obj A ◁ f) ⊗ₘ ((tensor C).obj B ◁ g)) := by
  rw [openVertex, openVertex, create_naturality_assoc, split_naturality_assoc,
    ← MonoidalCategory.whiskerLeft_comp, vertexBody_naturality, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- An open edge is natural in its object. -/
@[reassoc]
theorem openEdge_naturality (n : 𝟙_ (C × C) ⟶ L ⊗ (S ⊗ R')) (κL : (tensor C).obj L ⟶ 𝟙_ C)
    (κR : (tensor C).obj R' ⟶ 𝟙_ C) {a a' : C} (f : a ⟶ a') :
    f ≫ openEdge n κL κR a' = openEdge n κL κR a ≫ (tensor C).obj S ◁ f := by
  rw [openEdge, openEdge, create_naturality_assoc, capFirst_naturality_assoc, capLast_naturality]
  simp only [Category.assoc]

section Map

variable {p' q' k' L' S' R₁ R₁' K₀' A' K₁' B' K₂' : C × C}

/-- A change of the created word. -/
theorem create_map (n : 𝟙_ (C × C) ⟶ q) (g : q ⟶ q') (a : C) :
    create (n ≫ g) a = create n a ≫ (tensor C).map g ▷ a := by
  simp only [create, Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- Reading off the first factor commutes with a change of the factors. -/
@[reassoc]
theorem split_map (g : p ⟶ p') (h : q ⟶ q') (a : C) :
    (tensor C).map (g ⊗ₘ h) ▷ a ≫ split p' q' a =
      split p q a ≫ ((tensor C).map g ⊗ₘ ((tensor C).map h ▷ a)) := by
  rw [split, split, ← comp_whiskerRight_assoc, ← Functor.OplaxMonoidal.δ_natural,
    comp_whiskerRight_assoc, Category.assoc]
  congr 1
  monoidal

/-- Capping the first factor commutes with a change of the factors. -/
@[reassoc]
theorem capFirst_map (g : k ⟶ k') (h : q ⟶ q') (κ : (tensor C).obj k' ⟶ 𝟙_ C) (a : C) :
    (tensor C).map (g ⊗ₘ h) ▷ a ≫ capFirst κ q' a =
      capFirst ((tensor C).map g ≫ κ) q a ≫ (tensor C).map h ▷ a := by
  rw [capFirst, capFirst, split_map_assoc, Category.assoc, Category.assoc]
  congr 1
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality,
    comp_whiskerRight, Category.assoc]

/-- Capping the last factor commutes with a change of the factors. -/
@[reassoc]
theorem capLast_map (g : p ⟶ p') (h : k ⟶ k') (κ : (tensor C).obj k' ⟶ 𝟙_ C) (a : C) :
    (tensor C).map (g ⊗ₘ h) ▷ a ≫ capLast p' κ a =
      capLast p ((tensor C).map h ≫ κ) a ≫ (tensor C).map g ▷ a := by
  rw [capLast, capLast, split_map_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, half_naturality_left_assoc, Category.assoc, whiskerLeft_comp_assoc a,
    ← id_tensorHom ((tensor C).obj p), ← tensorHom_id ((tensor C).map g) a,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- The passage of the first object commutes with a change of the factors. -/
@[reassoc]
theorem passFirst_map (g : p ⟶ p') (h : q ⟶ q') (a b : C) :
    (tensor C).map (g ⊗ₘ h) ▷ (a ⊗ b) ≫ passFirst p' q' a b =
      passFirst p q a b ≫ (((tensor C).map g ▷ a) ⊗ₘ ((tensor C).map h ▷ b)) := by
  rw [passFirst, passFirst, split_map_assoc, Category.assoc, Category.assoc]
  congr 1
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (tensor C).map g ▷ (((tensor C).obj q ⊗ a) ⊗ b) ⊗≫
        (tensor C).obj p' ◁ (((tensor C).map h ▷ a ≫ (half q' a).hom) ▷ b) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((tensor C).map g ▷ (((tensor C).obj q ⊗ a) ⊗ b) ≫
        (tensor C).obj p' ◁ ((half q a).hom ▷ b)) ⊗≫
          (tensor C).obj p' ◁ a ◁ (tensor C).map h ▷ b ⊗≫ 𝟙 _ := by
      rw [half_naturality_left]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An open vertex of a changed word is the open vertex of the pulled back caps, then the
change. -/
theorem openVertex_map (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (gR : R ⟶ R₁) (g₀ : K₀ ⟶ K₀') (gA : A ⟶ A') (g₁ : K₁ ⟶ K₁') (gB : B ⟶ B')
    (g₂ : K₂ ⟶ K₂') (κ₀ : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂' ⟶ 𝟙_ C) (a b : C) :
    openVertex (n ≫ (gR ⊗ₘ (g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))))) κ₀ κ₁ κ₂ a b =
      openVertex n ((tensor C).map g₀ ≫ κ₀) ((tensor C).map g₁ ≫ κ₁)
          ((tensor C).map g₂ ≫ κ₂) a b ≫
        ((tensor C).map gR ⊗ₘ (((tensor C).map gA ▷ a) ⊗ₘ ((tensor C).map gB ▷ b))) := by
  have body : (tensor C).map (g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))) ▷ (a ⊗ b) ≫
      vertexBody κ₀ A' κ₁ B' κ₂ a b =
        vertexBody ((tensor C).map g₀ ≫ κ₀) A ((tensor C).map g₁ ≫ κ₁) B
          ((tensor C).map g₂ ≫ κ₂) a b ≫
            (((tensor C).map gA ▷ a) ⊗ₘ ((tensor C).map gB ▷ b)) := by
    rw [vertexBody, vertexBody, capFirst_map_assoc, passFirst_map_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, capFirst_map_assoc, capLast_map,
      Category.assoc, Category.assoc, ← id_tensorHom (_ ⊗ a), tensorHom_comp_tensorHom,
      Category.id_comp, Category.assoc]
  rw [openVertex, openVertex, create_map, Category.assoc, split_map_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, body, Category.assoc, Category.assoc,
    ← id_tensorHom ((tensor C).obj R), tensorHom_comp_tensorHom, Category.id_comp]

end Map

end LatticeConjectures.Modular
