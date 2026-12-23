import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Products.Basic

/-!
# Left module categories over a product `C × Dᴹᵒᵖ`

Let `C × Dᴹᵒᵖ` act on `M` from the left.  Acting with `(c, 𝟙)` and acting with `(𝟙, d)` commute up
to the isomorphism `exchange c m d`, which passes through the action of `(c, d)`.

* `fold f m`: acting with `b` and then with `a` is acting with `e`, for `f : a ⊗ b ≅ e`.
* `exchange_left`, `exchange_right`: the exchange respects the tensor products of `C` and of `D`.
-/

namespace Published3.ModuleFold

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {A : Type*} [Category A] [MonoidalCategory A] {M : Type*} [Category M]
  [MonoidalLeftAction A M]

/-- For an isomorphism `f : a ⊗ b ≅ e`, acting with `b` and then with `a` is acting with `e`. -/
def fold {a b e : A} (f : a ⊗ b ≅ e) (m : M) : a ⊙ₗ b ⊙ₗ m ≅ e ⊙ₗ m where
  hom := (αₗ a b m).inv ≫ f.hom ⊵ₗ m
  inv := f.inv ⊵ₗ m ≫ (αₗ a b m).hom

theorem fold_naturality {a b e a' b' e' : A} (f : a ⊗ b ≅ e) (f' : a' ⊗ b' ≅ e') (u : a ⟶ a')
    (v : b ⟶ b') (w : e ⟶ e') (h : (u ⊗ₘ v) ≫ f'.hom = f.hom ≫ w) {m m' : M} (g : m ⟶ m') :
    (u ⊙ₗₘ v ⊙ₗₘ g) ≫ (fold f' m').hom = (fold f m).hom ≫ (w ⊙ₗₘ g) := by
  simp only [fold, actionAssocIso_inv_naturality_assoc, Category.assoc]
  congr 1
  rw [← actionHom_id f'.hom, ← actionHom_comp, h, Category.comp_id, ← actionHom_id f.hom,
    ← actionHom_comp, Category.id_comp]

theorem fold_assoc {a b c x y z : A} (f : b ⊗ c ≅ x) (g : a ⊗ x ≅ z) (h : a ⊗ b ≅ y)
    (k : y ⊗ c ≅ z) (H : (α_ a b c).hom ≫ a ◁ f.hom ≫ g.hom = h.hom ▷ c ≫ k.hom) (m : M) :
    a ⊴ₗ (fold f m).hom ≫ (fold g m).hom = (fold h (c ⊙ₗ m)).hom ≫ (fold k m).hom := by
  have h₁ : a ⊴ₗ (f.hom ⊵ₗ m) ≫ (αₗ a x m).inv = (αₗ a (b ⊗ c) m).inv ≫ (a ◁ f.hom) ⊵ₗ m := by
    rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  have h₂ : h.hom ⊵ₗ (c ⊙ₗ m) ≫ (αₗ y c m).inv = (αₗ (a ⊗ b) c m).inv ≫ (h.hom ▷ c) ⊵ₗ m := by
    rw [whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  have h₃ : a ⊴ₗ (αₗ b c m).inv ≫ (αₗ a (b ⊗ c) m).inv =
      (αₗ a b (c ⊙ₗ m)).inv ≫ (αₗ (a ⊗ b) c m).inv ≫ (α_ a b c).hom ⊵ₗ m := by
    rw [← cancel_mono (αₗ a (b ⊗ c) m).hom, ← cancel_mono (a ⊴ₗ (αₗ b c m).hom)]
    simp only [Category.assoc, associator_actionHom, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.id_comp, actionHomRight_inv_hom]
  simp only [fold, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, ← comp_actionHomLeft, ← comp_actionHomLeft,
    ← comp_actionHomLeft, ← H]

section Product

open MonoidalOpposite

universe v₁ v₂ u₁ u₂

variable {C D : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- `(𝟙, d) ⊗ (c, 𝟙) ≅ (c, d)` -/
def boxRL (c : C) (d : D) : ((𝟙_ C, mop d) : C × Dᴹᵒᵖ) ⊗ (c, 𝟙_ Dᴹᵒᵖ) ≅ (c, mop d) :=
  Iso.prod (λ_ c) (ρ_ (mop d))

/-- `(c, 𝟙) ⊗ (𝟙, d) ≅ (c, d)` -/
def boxLR (c : C) (d : D) : ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊗ (𝟙_ C, mop d) ≅ (c, mop d) :=
  Iso.prod (ρ_ c) (λ_ (mop d))

variable (D) in
/-- `(c, 𝟙) ⊗ (c', 𝟙) ≅ (c ⊗ c', 𝟙)` -/
def boxLL (c c' : C) : ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊗ (c', 𝟙_ Dᴹᵒᵖ) ≅ (c ⊗ c', 𝟙_ Dᴹᵒᵖ) :=
  Iso.prod (Iso.refl _) (λ_ (𝟙_ Dᴹᵒᵖ))

variable (C) in
/-- `(𝟙, d') ⊗ (𝟙, d) ≅ (𝟙, d ⊗ d')` -/
def boxRR (d d' : D) :
    ((𝟙_ C, mop d') : C × Dᴹᵒᵖ) ⊗ (𝟙_ C, mop d) ≅ (𝟙_ C, mop (d ⊗ d')) :=
  Iso.prod (λ_ (𝟙_ C)) (Iso.refl _)

/-- The exchange `(𝟙, d) ⊙ (c, 𝟙) ⊙ m ≅ (c, 𝟙) ⊙ (𝟙, d) ⊙ m`. -/
def exchange (c : C) (m : M) (d : D) :
    ((𝟙_ C, mop d) : C × Dᴹᵒᵖ) ⊙ₗ ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊙ₗ m ≅
      ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊙ₗ ((𝟙_ C, mop d) : C × Dᴹᵒᵖ) ⊙ₗ m :=
  fold (boxRL c d) m ≪≫ (fold (boxLR c d) m).symm

theorem exchange_naturality {X X' : C} {m m' : M} {Z Z' : D} (f : X ⟶ X') (g : m ⟶ m')
    (h : Z ⟶ Z') :
    ((Prod.mkHom (𝟙 (𝟙_ C)) h.mop) ⊙ₗₘ (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊙ₗₘ g) ≫
      (exchange X' m' Z').hom =
    (exchange X m Z).hom ≫
      ((Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊙ₗₘ (Prod.mkHom (𝟙 (𝟙_ C)) h.mop) ⊙ₗₘ g) := by
  have h₁ := fold_naturality (boxRL X Z) (boxRL X' Z') (Prod.mkHom (𝟙 (𝟙_ C)) h.mop)
    (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) (Prod.mkHom f h.mop)
    (Prod.hom_ext (by simp [boxRL]) (by simp [boxRL])) g
  have h₂ := fold_naturality (boxLR X Z) (boxLR X' Z') (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ)))
    (Prod.mkHom (𝟙 (𝟙_ C)) h.mop) (Prod.mkHom f h.mop)
    (Prod.hom_ext (by simp [boxLR]) (by simp [boxLR])) g
  rw [exchange, exchange, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁, Iso.symm_hom,
    Iso.symm_hom, Category.assoc, ← cancel_mono (fold (boxLR X' Z') m').hom]
  simp only [Category.assoc, h₂, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- Three commutative squares of isomorphisms give a hexagon. -/
theorem hexagon_of_squares {N : Type*} [Category N] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y : N}
    {a : x₁ ≅ x₀} {b : x₁ ≅ y} {c : x₂ ≅ y} {d : x₂ ≅ x₄} {e : x₃ ≅ x₄} {f : x₀ ≅ x₅}
    {g : x₆ ≅ x₅} {l : x₃ ≅ x₆} {k : y ≅ x₅} {k' : x₄ ≅ x₅}
    (h₁ : a.hom ≫ f.hom = b.hom ≫ k.hom) (h₂ : e.hom ≫ k'.hom = l.hom ≫ g.hom)
    (h₃ : d.hom ≫ k'.hom = c.hom ≫ k.hom) :
    a.inv ≫ (b.hom ≫ c.inv) ≫ d.hom ≫ e.inv = (f.hom ≫ g.inv) ≫ l.inv := by
  have e₁ : a.inv ≫ b.hom = f.hom ≫ k.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : k'.inv ≫ e.inv = g.inv ≫ l.inv := by
    rw [← cancel_epi (g.hom), ← cancel_epi l.hom, ← Category.assoc l.hom, ← h₂]
    simp
  have e₃ : c.inv ≫ d.hom = k.hom ≫ k'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₃, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, reassoc_of% e₁, reassoc_of% e₃, Iso.inv_hom_id_assoc, e₂, Category.assoc]

theorem exchange_left (X Y : C) (m : M) (Z : D) :
    ((𝟙_ C, mop Z) : C × Dᴹᵒᵖ) ⊴ₗ (fold (boxLL D X Y) m).inv ≫
        (exchange X (((Y, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊙ₗ m) Z).hom ≫
          ((X, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊴ₗ (exchange Y m Z).hom =
      (exchange (X ⊗ Y) m Z).hom ≫
        (fold (boxLL D X Y) (((𝟙_ C, mop Z) : C × Dᴹᵒᵖ) ⊙ₗ m)).inv := by
  let K : ((X, mop Z) : C × Dᴹᵒᵖ) ⊗ (Y, 𝟙_ Dᴹᵒᵖ) ≅ (X ⊗ Y, mop Z) :=
    Iso.prod (Iso.refl _) (ρ_ (mop Z))
  let K' : ((X, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊗ (Y, mop Z) ≅ (X ⊗ Y, mop Z) :=
    Iso.prod (Iso.refl _) (λ_ (mop Z))
  have h₁ := fold_assoc (boxLL D X Y) (boxRL (X ⊗ Y) Z) (boxRL X Z) K
    (Prod.hom_ext (by simp [boxLL, boxRL, K]) (by simp [boxLL, boxRL, K])) m
  have h₂ := fold_assoc (boxLR Y Z) K' (boxLL D X Y) (boxLR (X ⊗ Y) Z)
    (Prod.hom_ext (by simp [boxLL, boxLR, K']) (by simp [boxLL, boxLR, K'])) m
  have h₃ := fold_assoc (boxRL Y Z) K' (boxLR X Z) K
    (Prod.hom_ext (by simp [boxLR, boxRL, K, K']) (by simp [boxLR, boxRL, K, K'])) m
  have h := hexagon_of_squares
    (a := ((curriedAction (C × Dᴹᵒᵖ) M).obj (𝟙_ C, mop Z)).mapIso (fold (boxLL D X Y) m))
    (d := ((curriedAction (C × Dᴹᵒᵖ) M).obj (X, 𝟙_ Dᴹᵒᵖ)).mapIso (fold (boxRL Y Z) m))
    (e := ((curriedAction (C × Dᴹᵒᵖ) M).obj (X, 𝟙_ Dᴹᵒᵖ)).mapIso (fold (boxLR Y Z) m)) h₁ h₂ h₃
  simp only [exchange, Iso.trans_hom, Iso.symm_hom, actionHomRight_comp]
  exact h

theorem exchange_right (X : C) (m : M) (W Z : D) :
    (exchange X m (W ⊗ Z)).hom ≫ ((X, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊴ₗ (fold (boxRR C W Z) m).inv =
      (fold (boxRR C W Z) (((X, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊙ₗ m)).inv ≫
        ((𝟙_ C, mop Z) : C × Dᴹᵒᵖ) ⊴ₗ (exchange X m W).hom ≫
          (exchange X (((𝟙_ C, mop W) : C × Dᴹᵒᵖ) ⊙ₗ m) Z).hom := by
  let J : ((𝟙_ C, mop Z) : C × Dᴹᵒᵖ) ⊗ (X, mop W) ≅ (X, mop (W ⊗ Z)) :=
    Iso.prod (λ_ X) (Iso.refl _)
  let J' : ((X, mop Z) : C × Dᴹᵒᵖ) ⊗ (𝟙_ C, mop W) ≅ (X, mop (W ⊗ Z)) :=
    Iso.prod (ρ_ X) (Iso.refl _)
  have h₁ := fold_assoc (boxRL X W) J (boxRR C W Z) (boxRL X (W ⊗ Z))
    (Prod.hom_ext (by simp [boxRR, boxRL, J]) (by simp [boxRR, boxRL, J])) m
  have h₂ := fold_assoc (boxRR C W Z) (boxLR X (W ⊗ Z)) (boxLR X Z) J'
    (Prod.hom_ext (by simp [boxRR, boxLR, J']) (by simp [boxRR, boxLR, J'])) m
  have h₃ := fold_assoc (boxLR X W) J (boxRL X Z) J'
    (Prod.hom_ext (by simp [boxLR, boxRL, J, J']) (by simp [boxLR, boxRL, J, J'])) m
  have h := hexagon_of_squares
    (b := ((curriedAction (C × Dᴹᵒᵖ) M).obj (𝟙_ C, mop Z)).mapIso (fold (boxRL X W) m))
    (c := ((curriedAction (C × Dᴹᵒᵖ) M).obj (𝟙_ C, mop Z)).mapIso (fold (boxLR X W) m))
    (l := ((curriedAction (C × Dᴹᵒᵖ) M).obj (X, 𝟙_ Dᴹᵒᵖ)).mapIso (fold (boxRR C W Z) m))
    h₁.symm h₂.symm h₃.symm
  simp only [exchange, Iso.trans_hom, Iso.symm_hom, actionHomRight_comp]
  exact h.symm

end Product

end Published3.ModuleFold
