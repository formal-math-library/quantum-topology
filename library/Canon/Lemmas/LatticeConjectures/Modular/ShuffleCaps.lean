import Canon.Lemmas.LatticeConjectures.Modular.OpenCompose
import Canon.Lemmas.LatticeConjectures.Modular.PairCaps

/-!
# Caps against interleavings

Paired caps of sheeted words may be regrouped and may exchange places; nested caps of an
interleaved word against the interleaved partners are the caps of the two parts side by side,
when on the partners' side the left part passes over.

## Main results

* `LatticeConjectures.Modular.map_shift_pairCap`: two caps exchange places.
* `LatticeConjectures.Modular.openVertex_union`: two open vertices as one of changed words.
* `LatticeConjectures.Modular.nested_left_step`, `LatticeConjectures.Modular.nested_right_step`:
  one more pair round two families of nested caps.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Pairs

variable {p q r q' : C × C}

/-- The first two of three paired caps exchange places. -/
theorem map_shift_pairCap (κp : (tensor C).obj p ⟶ 𝟙_ C) (κq : (tensor C).obj q ⟶ 𝟙_ C)
    (κr : (tensor C).obj r ⟶ 𝟙_ C) :
    (tensor C).map (shift p q r).hom ≫ pairCap κq (pairCap κp κr) =
      pairCap κp (pairCap κq κr) := by
  have h : (tensor C).map ((crossing p q).hom ▷ r) ≫ pairCap (pairCap κq κp) κr =
      pairCap (pairCap κp κq) κr := by
    rw [map_whiskerRight_pairCap, map_crossing_pairCap]
  simp only [shift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.map_comp,
    Category.assoc]
  rw [pairCap_assoc, h, ← pairCap_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp]

end Pairs

/-- A cap round two families of nested caps, the new point in the left family. -/
theorem nested_left_step {X X' l r L R la ra acc : C} (c : X ⊗ X' ⟶ 𝟙_ C)
    (cl : l ⊗ L ⟶ X' ⊗ la) (cr : r ⊗ R ⟶ ra) (ha : la ⊗ ra ⟶ acc) :
    (α_ X l r).hom ▷ (L ⊗ R) ≫ (α_ X (l ⊗ r) (L ⊗ R)).hom ≫
        X ◁ (((α_ l r (L ⊗ R)).hom ≫ l ◁ ((α_ r L R).inv ≫ (β_ L r).inv ▷ R ≫ (α_ L r R).hom) ≫
          (α_ l L (r ⊗ R)).inv) ≫ (cl ⊗ₘ cr) ≫ (α_ X' la ra).hom ≫ X' ◁ ha) ≫
        (α_ X X' acc).inv ≫ c ▷ acc ≫ (λ_ acc).hom =
      ((α_ (X ⊗ l) r (L ⊗ R)).hom ≫
        (X ⊗ l) ◁ ((α_ r L R).inv ≫ (β_ L r).inv ▷ R ≫ (α_ L r R).hom) ≫
          (α_ (X ⊗ l) L (r ⊗ R)).inv) ≫
        (((α_ X l L).hom ≫ X ◁ cl ≫ (α_ X X' la).inv ≫ c ▷ la ≫ (λ_ la).hom) ⊗ₘ cr) ≫ ha := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫ X ◁ cl ▷ (r ⊗ R) ⊗≫ X ◁ X' ◁ la ◁ cr ⊗≫
        ((X ⊗ X') ◁ ha ≫ c ▷ acc) ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫ X ◁ cl ▷ (r ⊗ R) ⊗≫
        (((X ⊗ X') ⊗ la) ◁ cr ≫ (c ▷ la) ▷ ra) ⊗≫ ha ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [tensorHom_def]; monoidal

/-- A cap round two families of nested caps, the new point in the right family. -/
theorem nested_right_step {X X' l r L R la ra acc : C} (c : X ⊗ X' ⟶ 𝟙_ C)
    (cl : l ⊗ L ⟶ la) (cr : r ⊗ R ⟶ X' ⊗ ra) (ha : la ⊗ ra ⟶ acc) :
    ((α_ l X r).inv ≫ (β_ l X).hom ▷ r ≫ (α_ X l r).hom) ▷ (L ⊗ R) ≫
        (α_ X (l ⊗ r) (L ⊗ R)).hom ≫
        X ◁ (((α_ l r (L ⊗ R)).hom ≫ l ◁ ((α_ r L R).inv ≫ (β_ L r).inv ▷ R ≫ (α_ L r R).hom) ≫
          (α_ l L (r ⊗ R)).inv) ≫ (cl ⊗ₘ cr) ≫
            (α_ la X' ra).inv ≫ (β_ la X').hom ▷ ra ≫ (α_ X' la ra).hom ≫ X' ◁ ha) ≫
        (α_ X X' acc).inv ≫ c ▷ acc ≫ (λ_ acc).hom =
      ((α_ l (X ⊗ r) (L ⊗ R)).hom ≫
        l ◁ ((α_ (X ⊗ r) L R).inv ≫ (β_ L (X ⊗ r)).inv ▷ R ≫ (α_ L (X ⊗ r) R).hom) ≫
          (α_ l L ((X ⊗ r) ⊗ R)).inv) ≫
        (cl ⊗ₘ ((α_ X r R).hom ≫ X ◁ cr ≫ (α_ X X' ra).inv ≫ c ▷ ra ≫ (λ_ ra).hom)) ≫ ha := by
  -- the cap reached round the left family
  have slide : X ◁ (β_ la X').hom ≫ (α_ X X' la).inv ≫ c ▷ la ≫ (λ_ la).hom =
      (α_ X la X').inv ≫ (β_ la X).inv ▷ X' ≫ (α_ la X X').hom ≫ la ◁ c ≫ (ρ_ la).hom := by
    have h := BraidedCategory.braiding_naturality_right la c
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    rw [Iso.eq_inv_comp, ← cancel_epi ((β_ la X).hom ▷ X'), ← cancel_epi (α_ la X X').inv]
    simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_mono (λ_ la).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h ⊢
    exact h.symm
  have nat : X ◁ cl ≫ (β_ la X).inv = (β_ (l ⊗ L) X).inv ≫ cl ▷ X :=
    BraidedCategory.braiding_inv_naturality_right X cl
  calc
    _ = 𝟙 _ ⊗≫ (β_ l X).hom ▷ (r ⊗ L ⊗ R) ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫
        X ◁ cl ▷ (r ⊗ R) ⊗≫ X ◁ la ◁ cr ⊗≫ (X ◁ (β_ la X').hom) ▷ ra ⊗≫
        ((X ⊗ X') ◁ ha ≫ c ▷ acc) ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ l X).hom ▷ (r ⊗ L ⊗ R) ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫
        X ◁ cl ▷ (r ⊗ R) ⊗≫ X ◁ la ◁ cr ⊗≫
        (X ◁ (β_ la X').hom ≫ (α_ X X' la).inv ≫ c ▷ la ≫ (λ_ la).hom) ▷ ra ⊗≫ ha := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ l X).hom ▷ (r ⊗ L ⊗ R) ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫
        X ◁ cl ▷ (r ⊗ R) ⊗≫ ((X ⊗ la) ◁ cr ≫ (β_ la X).inv ▷ (X' ⊗ ra)) ⊗≫
        la ◁ c ▷ ra ⊗≫ ha := by
      rw [slide]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ l X).hom ▷ (r ⊗ L ⊗ R) ⊗≫ X ◁ l ◁ ((β_ L r).inv ▷ R) ⊗≫
        (X ◁ cl ≫ (β_ la X).inv) ▷ (r ⊗ R) ⊗≫ la ◁ X ◁ cr ⊗≫ la ◁ c ▷ ra ⊗≫ ha := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ l X).hom ▷ (r ⊗ L ⊗ R) ⊗≫
        ((X ⊗ l) ◁ ((β_ L r).inv ▷ R) ≫ (β_ l X).inv ▷ ((L ⊗ r) ⊗ R)) ⊗≫
        l ◁ (β_ L X).inv ▷ (r ⊗ R) ⊗≫ cl ▷ (X ⊗ r ⊗ R) ⊗≫
        la ◁ X ◁ cr ⊗≫ la ◁ c ▷ ra ⊗≫ ha := by
      rw [nat, BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ l X).hom ≫ (β_ l X).inv) ▷ (r ⊗ L ⊗ R) ⊗≫
        l ◁ X ◁ (β_ L r).inv ▷ R ⊗≫ l ◁ (β_ L X).inv ▷ (r ⊗ R) ⊗≫ cl ▷ (X ⊗ r ⊗ R) ⊗≫
        la ◁ X ◁ cr ⊗≫ la ◁ c ▷ ra ⊗≫ ha := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [Iso.hom_inv_id, BraidedCategory.braiding_tensor_right_inv]
      simp only [tensorHom_def]
      monoidal

/-- The caps of two parts side by side, after the partners' parts changed places, are nested. -/
theorem nested_swap {l r L R : C} (cl : l ⊗ L ⟶ 𝟙_ C) (cr : r ⊗ R ⟶ 𝟙_ C) :
    (l ⊗ r) ◁ (β_ L R).inv ≫
        ((α_ l r (L ⊗ R)).hom ≫ l ◁ ((α_ r L R).inv ≫ (β_ L r).inv ▷ R ≫ (α_ L r R).hom) ≫
          (α_ l L (r ⊗ R)).inv) ≫ (cl ⊗ₘ cr) ≫ (λ_ (𝟙_ C)).hom =
      (α_ l r (R ⊗ L)).hom ≫ l ◁ ((α_ r R L).inv ≫ cr ▷ L ≫ (λ_ L).hom) ≫ cl := by
  have h := BraidedCategory.braiding_inv_naturality_left cr L
  calc
    _ = 𝟙 _ ⊗≫ l ◁ (r ◁ (β_ L R).inv ≫ (α_ r L R).inv ≫ (β_ L r).inv ▷ R ≫ (α_ L r R).hom ≫
        L ◁ cr) ⊗≫ cl ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ l ◁ ((α_ r R L).inv ≫ (β_ L (r ⊗ R)).inv ≫ L ◁ cr) ⊗≫ cl ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = _ := by
      rw [← h, braiding_inv_tensorUnit_right]; monoidal

/-- Caps of sheeted words nested outside the functor to one object are nested inside it. -/
theorem nested_tensor {W W' R R' : C × C} (c : W ⊗ R ⟶ 𝟙_ (C × C)) (c' : W' ⊗ R' ⟶ 𝟙_ (C × C)) :
    μ (tensor C) W' W ▷ (tensor C).obj (R ⊗ R') ≫ μ (tensor C) (W' ⊗ W) (R ⊗ R') ≫
        (tensor C).map ((α_ W' W (R ⊗ R')).hom ≫ W' ◁ ((α_ W R R').inv ≫ c ▷ R' ≫ (λ_ R').hom) ≫
          c') ≫ η (tensor C) =
      ((tensor C).obj W' ⊗ (tensor C).obj W) ◁ δ (tensor C) R R' ≫ (α_ _ _ _).hom ≫
        (tensor C).obj W' ◁ ((α_ _ _ _).inv ≫
          (μ (tensor C) W R ≫ (tensor C).map c ≫ η (tensor C)) ▷ _ ≫ (λ_ _).hom) ≫
        μ (tensor C) W' R' ≫ (tensor C).map c' ≫ η (tensor C) := by
  have inner : (α_ _ _ _).inv ≫ (μ (tensor C) W R ≫ (tensor C).map c ≫ η (tensor C)) ▷
      (tensor C).obj R' ≫ (λ_ _).hom = (tensor C).obj W ◁ μ (tensor C) R R' ≫
        μ (tensor C) W (R ⊗ R') ≫ (tensor C).map ((α_ W R R').inv ≫ c ▷ R' ≫ (λ_ R').hom) := by
    rw [comp_whiskerRight, comp_whiskerRight, Functor.LaxMonoidal.left_unitality]
    simp only [Category.assoc, ← comp_whiskerRight_assoc (η (tensor C)), Functor.Monoidal.η_ε,
      id_whiskerRight, Category.id_comp, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.associativity_inv_assoc, Functor.map_comp]
  rw [inner]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← associator_naturality_right_assoc, ← whiskerLeft_comp_assoc _ (δ (tensor C) R R'),
    Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← Functor.LaxMonoidal.associativity_assoc]

/-- Caps of sheeted words that nest inside the functor to one object nest outside it. -/
theorem nested_tensor_caps {W W' W'' R R' R'' : C × C} {g : W' ⊗ W ⟶ W''} {g' : R ⊗ R' ⟶ R''}
    {c'' : W'' ⊗ R'' ⟶ 𝟙_ (C × C)} (c : W ⊗ R ⟶ 𝟙_ (C × C)) (c' : W' ⊗ R' ⟶ 𝟙_ (C × C))
    (h : (g ⊗ₘ g') ≫ c'' = (α_ W' W (R ⊗ R')).hom ≫
      W' ◁ ((α_ W R R').inv ≫ c ▷ R' ≫ (λ_ R').hom) ≫ c') :
    ((μ (tensor C) W' W ≫ (tensor C).map g) ⊗ₘ (tensor C).map g') ≫
        μ (tensor C) W'' R'' ≫ (tensor C).map c'' ≫ η (tensor C) =
      ((tensor C).obj W' ⊗ (tensor C).obj W) ◁ δ (tensor C) R R' ≫ (α_ _ _ _).hom ≫
        (tensor C).obj W' ◁ ((α_ _ _ _).inv ≫
          (μ (tensor C) W R ≫ (tensor C).map c ≫ η (tensor C)) ▷ _ ≫ (λ_ _).hom) ≫
        μ (tensor C) W' R' ≫ (tensor C).map c' ≫ η (tensor C) := by
  rw [← whiskerRight_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.map_comp_assoc, h, nested_tensor]

/-- Two open vertices with capped root sides, read as one open vertex of changed words. -/
theorem openVertex_union {R R' R'' K₀ K₀' K₀'' A A' A'' K₁ K₁' K₁'' B B' B'' K₂ K₂' K₂'' : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (n' : 𝟙_ (C × C) ⟶ R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))))
    {gR : R ⊗ R' ⟶ R''} {g₀ : K₀' ⊗ K₀ ⟶ K₀''} {gA : A' ⊗ A ⟶ A''} {g₁ : K₁' ⊗ K₁ ⟶ K₁''}
    {gB : B' ⊗ B ⟶ B''} {g₂ : K₂' ⊗ K₂ ⟶ K₂''}
    {κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C} {κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C}
    {κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C} {κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C}
    {κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C} {κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C}
    {κ₀'' : (tensor C).obj K₀'' ⟶ 𝟙_ C} {κ₁'' : (tensor C).obj K₁'' ⟶ 𝟙_ C}
    {κ₂'' : (tensor C).obj K₂'' ⟶ 𝟙_ C}
    {n'' : 𝟙_ (C × C) ⟶ R'' ⊗ (K₀'' ⊗ (A'' ⊗ (K₁'' ⊗ (B'' ⊗ K₂''))))}
    {Z Z' Z'' : C} {e : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C} {e' : Z' ⊗ (tensor C).obj R' ⟶ 𝟙_ C}
    {e'' : Z'' ⊗ (tensor C).obj R'' ⟶ 𝟙_ C} {gZ : Z' ⊗ Z ⟶ Z''}
    (hn : ((λ_ _).inv ≫ (n' ⊗ₘ n) ≫ vertexShuffle R' K₀' A' K₁' B' K₂' R K₀ A K₁ B K₂) ≫
      (gR ⊗ₘ (g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂))))) = n'')
    (hR : (gZ ⊗ₘ (tensor C).map gR) ≫ e'' = (Z' ⊗ Z) ◁ δ (tensor C) R R' ≫ (α_ Z' Z _).hom ≫
      Z' ◁ ((α_ Z _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫ e')
    (h₀ : (tensor C).map g₀ ≫ κ₀'' = pairCap κ₀' κ₀)
    (h₁ : (tensor C).map g₁ ≫ κ₁'' = pairCap κ₁' κ₁)
    (h₂ : (tensor C).map g₂ ≫ κ₂'' = pairCap κ₂' κ₂) (a b : C) :
    gZ ▷ (a ⊗ b) ≫ Z'' ◁ openVertex n'' κ₀'' κ₁'' κ₂'' a b ≫ (α_ _ _ _).inv ≫ e'' ▷ _ ≫
        (λ_ _).hom =
      ((α_ Z' Z (a ⊗ b)).hom ≫
        Z' ◁ (Z ◁ openVertex n κ₀ κ₁ κ₂ a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫
        (Z' ◁ openVertex n' κ₀' κ₁' κ₂' ((tensor C).obj A ⊗ a) ((tensor C).obj B ⊗ b) ≫
          (α_ _ _ _).inv ≫ e' ▷ _ ≫ (λ_ _).hom) ≫
        ((α_ _ _ a).inv ⊗ₘ (α_ _ _ b).inv)) ≫
        (((μ (tensor C) A' A ≫ (tensor C).map gA) ▷ a) ⊗ₘ
          ((μ (tensor C) B' B ≫ (tensor C).map gB) ▷ b)) := by
  rw [openVertex_comp_capped, ← hn, openVertex_map, h₀, h₁, h₂]
  have legs : ∀ {X Y : C × C} (g : X ⊗ Y ⟶ A'') (y : C), δ (tensor C) X Y ▷ y ≫
      (μ (tensor C) X Y ≫ (tensor C).map g) ▷ y = (tensor C).map g ▷ y := fun g y => by
    rw [← comp_whiskerRight, Functor.Monoidal.δ_μ_assoc]
  have legs' : ∀ {X Y : C × C} (g : X ⊗ Y ⟶ B'') (y : C), δ (tensor C) X Y ▷ y ≫
      (μ (tensor C) X Y ≫ (tensor C).map g) ▷ y = (tensor C).map g ▷ y := fun g y => by
    rw [← comp_whiskerRight, Functor.Monoidal.δ_μ_assoc]
  simp only [Category.assoc, tensorHom_comp_tensorHom, legs, legs']
  rw [← hR, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 1
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  simp only [tensorHom_def']
  monoidal

end LatticeConjectures.Modular
