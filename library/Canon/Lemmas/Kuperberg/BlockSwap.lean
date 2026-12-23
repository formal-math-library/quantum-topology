/-
The symmetry of two blocks of factors of a tensor power as a word of exchanges of neighbours.
-/
import Canon.Lemmas.Kuperberg.SwapWord
import Canon.Lemmas.Kuperberg.ObjectRelabel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exchanging blocks of factors of a tensor power

Kuperberg's rule for a Hopf object places the circles of a diagram side by side, each with a
block of factors of the tensor power of `H`. Renumbering the circles exchanges blocks. This file
shows that the symmetry of the category on two blocks which follow each other is a word of
exchanges of neighbours:

* `Kuperberg.swapWord_map_add`: a word shifted by the length of a list acts behind the factors
  of the list.
* `Kuperberg.frontHom`, `Kuperberg.swapWord_range_reverse`: the exchanges at `a - 1, …, 1, 0`
  lead the factor behind a block of `a` factors to the front, through the symmetry of the block
  and the factor.
* `Kuperberg.blockHom`, `Kuperberg.swapWord_blockWord`: the word `Kuperberg.blockWord a b` is
  the symmetry of a block of `a` factors and the block of `b` factors behind it.

The proofs are the two hexagon identities, by induction on the blocks.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w}

/-- A word shifted by one place acts behind the first factor. -/
theorem swapWord_map_succ (H : C) (n : ℕ) (w : List ℕ) :
    swapWord H (n + 1) (w.map (· + 1)) = H ◁ swapWord H n w := by
  induction w with
  | nil => exact (whiskerLeft_id _ _).symm
  | cons i w ih =>
    change swap H (n + 1) (i + 1) ≫ swapWord H (n + 1) (w.map (· + 1)) =
      H ◁ (swap H n i ≫ swapWord H n w)
    rw [ih, whiskerLeft_comp, swap_succ]
    rfl

/-- A word shifted by the length of a list acts behind the factors of the list. -/
theorem swapWord_map_add (H : C) (l₁ l₂ : List X) (w : List ℕ) :
    swapWord H (l₁ ++ l₂).length (w.map (· + l₁.length)) =
      (tensorPowAppend H l₁ l₂).inv ≫ tensorPow H l₁.length ◁ swapWord H l₂.length w ≫
        (tensorPowAppend H l₁ l₂).hom := by
  induction l₁ with
  | nil =>
    change swapWord H l₂.length (w.map (· + 0)) =
      (λ_ _).inv ≫ 𝟙_ C ◁ swapWord H l₂.length w ≫ (λ_ _).hom
    simp
  | cons x l₁ ih =>
    have hw : w.map (· + (x :: l₁).length) = (w.map (· + l₁.length)).map (· + 1) := by
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    rw [hw]
    change swapWord H ((l₁ ++ l₂).length + 1) _ = _
    rw [swapWord_map_succ, ih]
    change _ = (H ◁ (tensorPowAppend H l₁ l₂).inv ≫ (α_ H _ _).inv) ≫
      (H ⊗ tensorPow H l₁.length) ◁ swapWord H l₂.length w ≫
      (α_ H _ _).hom ≫ H ◁ (tensorPowAppend H l₁ l₂).hom
    simp

/-- The exchange of the first two factors commutes with morphisms of the other factors. -/
theorem swapFirst_naturality (H : C) {Y Y' : C} (f : Y ⟶ Y') :
    H ◁ H ◁ f ≫ (α_ H H Y').inv ≫ (β_ H H).hom ▷ Y' ≫ (α_ H H Y').hom =
      ((α_ H H Y).inv ≫ (β_ H H).hom ▷ Y ≫ (α_ H H Y).hom) ≫ H ◁ H ◁ f := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The morphism which leads the factor behind a block of factors to the front: the symmetry of
the category on the block and the factor, between the isomorphisms which split the tensor power
into the block, the factor and the rest. -/
def frontHom (H : C) (l₁ : List X) (y : X) (s : List X) :
    tensorPow H (l₁ ++ y :: s).length ⟶ H ⊗ tensorPow H (l₁ ++ s).length :=
  (tensorPowAppend H l₁ (y :: s)).inv ≫
    (α_ (tensorPow H l₁.length) H (tensorPow H s.length)).inv ≫
    (β_ (tensorPow H l₁.length) H).hom ▷ tensorPow H s.length ≫
    (α_ H (tensorPow H l₁.length) (tensorPow H s.length)).hom ≫
    H ◁ (tensorPowAppend H l₁ s).hom

/-- No block: the factor is at the front already. -/
theorem frontHom_nil (H : C) (y : X) (s : List X) : frontHom H [] y s = 𝟙 _ := by
  change (λ_ (H ⊗ tensorPow H s.length)).inv ≫ (α_ (𝟙_ C) H (tensorPow H s.length)).inv ≫
    (β_ (𝟙_ C) H).hom ▷ tensorPow H s.length ≫ (α_ H (𝟙_ C) (tensorPow H s.length)).hom ≫
    H ◁ (λ_ (tensorPow H s.length)).hom = 𝟙 _
  rw [braiding_tensorUnit_left]
  monoidal

/-- The first hexagon identity between two morphisms which split off a block and the rest. -/
theorem front_cons_aux {H A S T U : C} (p : U ⟶ A ⊗ (H ⊗ S)) (q : A ⊗ S ⟶ T) :
    (H ◁ p ≫ (α_ H A (H ⊗ S)).inv) ≫ (α_ (H ⊗ A) H S).inv ≫ (β_ (H ⊗ A) H).hom ▷ S ≫
        (α_ H (H ⊗ A) S).hom ≫ H ◁ ((α_ H A S).hom ≫ H ◁ q) =
      H ◁ (p ≫ (α_ A H S).inv ≫ (β_ A H).hom ▷ S ≫ (α_ H A S).hom ≫ H ◁ q) ≫
        (α_ H H T).inv ≫ (β_ H H).hom ▷ T ≫ (α_ H H T).hom := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [swapFirst_naturality, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- A block with one more factor: the factor passes the smaller block behind the new factor and
is then exchanged with it. -/
theorem frontHom_cons (H : C) (x : X) (l₁ : List X) (y : X) (s : List X) :
    frontHom H (x :: l₁) y s =
      H ◁ frontHom H l₁ y s ≫ (α_ H H (tensorPow H (l₁ ++ s).length)).inv ≫
        (β_ H H).hom ▷ tensorPow H (l₁ ++ s).length ≫
        (α_ H H (tensorPow H (l₁ ++ s).length)).hom :=
  front_cons_aux (tensorPowAppend H l₁ (y :: s)).inv (tensorPowAppend H l₁ s).hom

/-- The numbers `a, …, 1, 0` are the numbers `a - 1, …, 0` shifted by one, followed by `0`. -/
theorem range_succ_reverse (a : ℕ) :
    (List.range (a + 1)).reverse = (List.range a).reverse.map (· + 1) ++ [0] := by
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]

/-- A morphism behind the first factor followed by the exchange of the first two factors, seen
at a tensor power of equal length. -/
theorem whiskerLeft_comp_swap_eqToHom (H : C) {n m : ℕ} (e : n = m + 1)
    (f : tensorPow H n ⟶ tensorPow H n) (g : tensorPow H n ⟶ H ⊗ tensorPow H m)
    (h : f ≫ eqToHom (congrArg (tensorPow H) e) = g) :
    (H ◁ f ≫ swap H (n + 1) 0) ≫ eqToHom (congrArg (tensorPow H) (congrArg (· + 1) e)) =
      H ◁ g ≫ (α_ H H (tensorPow H m)).inv ≫ (β_ H H).hom ▷ tensorPow H m ≫
        (α_ H H (tensorPow H m)).hom := by
  subst e
  rw [eqToHom_refl, Category.comp_id] at h
  rw [eqToHom_refl, Category.comp_id, h]
  rfl

/-- The exchanges at `a - 1, …, 1, 0` lead the factor behind a block of `a` factors to the
front. -/
theorem swapWord_range_reverse (H : C) (l₁ : List X) (y : X) (s : List X) :
    swapWord H (l₁ ++ y :: s).length (List.range l₁.length).reverse ≫
        eqToHom (congrArg (tensorPow H)
          (show (l₁ ++ y :: s).length = (l₁ ++ s).length + 1 by
            simp only [List.length_append, List.length_cons]; omega)) =
      frontHom H l₁ y s := by
  induction l₁ with
  | nil =>
    rw [frontHom_nil]
    exact (Category.id_comp _).trans (eqToHom_refl _ _)
  | cons x l₁ ih =>
    rw [frontHom_cons]
    have hw : (List.range (x :: l₁).length).reverse =
        (List.range l₁.length).reverse.map (· + 1) ++ [0] := range_succ_reverse _
    rw [hw, swapWord_append]
    change (swapWord H ((l₁ ++ y :: s).length + 1) _ ≫
      swap H ((l₁ ++ y :: s).length + 1) 0 ≫ 𝟙 _) ≫ _ = _
    rw [swapWord_map_succ, Category.comp_id]
    have e : (l₁ ++ y :: s).length = (l₁ ++ s).length + 1 := by
      simp only [List.length_append, List.length_cons]; omega
    exact whiskerLeft_comp_swap_eqToHom H e _ _ ih

/-- The morphism which exchanges two blocks of factors that follow each other: the symmetry of
the category on the two blocks, between the isomorphisms which split the tensor power into the
two blocks and the rest. -/
def blockHom (H : C) (l₁ l₂ r : List X) :
    tensorPow H (l₁ ++ (l₂ ++ r)).length ⟶ tensorPow H (l₂ ++ (l₁ ++ r)).length :=
  (tensorPowAppend H l₁ (l₂ ++ r)).inv ≫
    tensorPow H l₁.length ◁ (tensorPowAppend H l₂ r).inv ≫
    (α_ (tensorPow H l₁.length) (tensorPow H l₂.length) (tensorPow H r.length)).inv ≫
    (β_ (tensorPow H l₁.length) (tensorPow H l₂.length)).hom ▷ tensorPow H r.length ≫
    (α_ (tensorPow H l₂.length) (tensorPow H l₁.length) (tensorPow H r.length)).hom ≫
    tensorPow H l₂.length ◁ (tensorPowAppend H l₁ r).hom ≫
    (tensorPowAppend H l₂ (l₁ ++ r)).hom

/-- The symmetry with the unit object, between two splittings. -/
theorem block_nil_aux {A R T : C} (q : A ⊗ R ≅ T) :
    q.inv ≫ A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ C) R).inv ≫ (β_ A (𝟙_ C)).hom ▷ R ≫
      (α_ (𝟙_ C) A R).hom ≫ 𝟙_ C ◁ q.hom ≫ (λ_ T).hom = 𝟙 T := by
  rw [← cancel_epi q.hom, Iso.hom_inv_id_assoc, braiding_tensorUnit_right, Category.comp_id]
  monoidal

/-- An empty second block: nothing moves. -/
theorem blockHom_nil (H : C) (l₁ r : List X) : blockHom H l₁ [] r = 𝟙 _ :=
  block_nil_aux (tensorPowAppend H l₁ r)

/-- A morphism of the rest passes the symmetry of a block and a factor. -/
@[reassoc]
theorem block_exchange_aux {A H V V' : C} (c : V ⟶ V') :
    (β_ A H).hom ▷ V ≫ (α_ H A V).hom ≫ H ◁ A ◁ c =
      (A ⊗ H) ◁ c ≫ (β_ A H).hom ▷ V' ≫ (α_ H A V').hom := by
  rw [← associator_naturality_right, whisker_exchange_assoc]

/-- The second hexagon identity between morphisms which split off two blocks and the rest. -/
theorem block_cons_aux {H A B R U V W Z Y : C} (p : U ⟶ A ⊗ (H ⊗ V)) (c : V ⟶ B ⊗ R)
    (q : A ⊗ V ≅ W) (d : A ⊗ R ⟶ Z) (e : B ⊗ Z ⟶ Y) :
    p ≫ A ◁ (H ◁ c ≫ (α_ H B R).inv) ≫ (α_ A (H ⊗ B) R).inv ≫ (β_ A (H ⊗ B)).hom ▷ R ≫
        (α_ (H ⊗ B) A R).hom ≫ (H ⊗ B) ◁ d ≫ (α_ H B Z).hom ≫ H ◁ e =
      (p ≫ (α_ A H V).inv ≫ (β_ A H).hom ▷ V ≫ (α_ H A V).hom ≫ H ◁ q.hom) ≫
        H ◁ (q.inv ≫ A ◁ c ≫ (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom ≫ B ◁ d ≫
          e) := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc H q.hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    block_exchange_aux_assoc, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- A second block with one more factor: the factor passes the first block, and behind it the
rest of the second block does. -/
theorem blockHom_cons (H : C) (l₁ : List X) (y : X) (l₂ r : List X) :
    blockHom H l₁ (y :: l₂) r = frontHom H l₁ y (l₂ ++ r) ≫ H ◁ blockHom H l₁ l₂ r :=
  block_cons_aux (tensorPowAppend H l₁ (y :: (l₂ ++ r))).inv (tensorPowAppend H l₂ r).inv
    (tensorPowAppend H l₁ (l₂ ++ r)) (tensorPowAppend H l₁ r).hom
    (tensorPowAppend H l₂ (l₁ ++ r)).hom

/-- A word followed by a word shifted by one place, seen at tensor powers of equal lengths. -/
theorem swapWord_comp_map_succ_eqToHom (H : C) {n m k : ℕ} (e₁ : n = m + 1) (e₂ : m = k)
    (w₁ w₂ : List ℕ) :
    (swapWord H n w₁ ≫ swapWord H n (w₂.map (· + 1))) ≫
        eqToHom (congrArg (tensorPow H) (e₁.trans (congrArg (· + 1) e₂))) =
      (swapWord H n w₁ ≫ eqToHom (congrArg (tensorPow H) e₁)) ≫
        H ◁ (swapWord H m w₂ ≫ eqToHom (congrArg (tensorPow H) e₂)) := by
  subst e₁ e₂
  simp only [eqToHom_refl, Category.comp_id, swapWord_map_succ]
  rfl

/-- The word `Kuperberg.blockWord` gives the morphism which exchanges two blocks of factors. -/
theorem swapWord_blockWord (H : C) (l₁ l₂ r : List X) :
    swapWord H (l₁ ++ (l₂ ++ r)).length (blockWord l₁.length l₂.length) ≫
        eqToHom (congrArg (tensorPow H)
          (show (l₁ ++ (l₂ ++ r)).length = (l₂ ++ (l₁ ++ r)).length by
            simp only [List.length_append]; omega)) =
      blockHom H l₁ l₂ r := by
  induction l₂ with
  | nil =>
    rw [blockHom_nil]
    exact (Category.id_comp _).trans (eqToHom_refl _ _)
  | cons y l₂ ih =>
    have e₁ : (l₁ ++ y :: (l₂ ++ r)).length = (l₁ ++ (l₂ ++ r)).length + 1 := by
      simp only [List.length_append, List.length_cons]; omega
    have e₂ : (l₁ ++ (l₂ ++ r)).length = (l₂ ++ (l₁ ++ r)).length := by
      simp only [List.length_append]; omega
    rw [blockHom_cons, ← ih, ← swapWord_range_reverse]
    change swapWord H (l₁ ++ y :: (l₂ ++ r)).length
      ((List.range l₁.length).reverse ++ (blockWord l₁.length l₂.length).map (· + 1)) ≫ _ = _
    rw [swapWord_append]
    exact swapWord_comp_map_succ_eqToHom H e₁ e₂ _ _

end Kuperberg
