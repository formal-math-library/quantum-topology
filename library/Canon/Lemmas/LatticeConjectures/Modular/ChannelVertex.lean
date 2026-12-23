import Canon.Lemmas.LatticeConjectures.Modular.ChannelRoot
import Canon.Lemmas.LatticeConjectures.Modular.ShuffleCaps

/-!
# Open vertices in channels

An open vertex is linear in its caps and vanishes with its word. Its root side, capped and then
restricted, and the channels on its six sides are those of the whole word of the vertex.

## Main results

* `LatticeConjectures.Modular.openVertex_sum`, `LatticeConjectures.Modular.openVertex_eq_zero`.
* `LatticeConjectures.Modular.openVertex_map_restrict`: a change of all six sides.
* `LatticeConjectures.Modular.wordChannel_sixShuffle`: two layers of six sides in channels.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace LatticeConjectures.Modular

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {R K₀ A K₁ B K₂ R₁ K₀' A' K₁' B' K₂' : C × C}

/-- An open vertex whose word is changed on every side, with the root side capped and restricted
and the legs merged. -/
theorem openVertex_map_restrict {A₁ A₂ B₁ B₂ : C × C} {Z Z' : C} (q : Z' ⟶ Z)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ ((A₁ ⊗ A₂) ⊗ (K₁ ⊗ ((B₁ ⊗ B₂) ⊗ K₂)))))
    {gR : R ⟶ R₁} (g₀ : K₀ ⟶ K₀') (gA : A₁ ⊗ A₂ ⟶ A') (g₁ : K₁ ⟶ K₁') (gB : B₁ ⊗ B₂ ⟶ B')
    (g₂ : K₂ ⟶ K₂') (κ₀ : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂' ⟶ 𝟙_ C) {e : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C}
    {e' : Z' ⊗ (tensor C).obj R₁ ⟶ 𝟙_ C}
    (h : q ▷ (tensor C).obj R ≫ e = Z' ◁ (tensor C).map gR ≫ e') (a b : C) :
    q ▷ (a ⊗ b) ≫
        ((Z ◁ openVertex n ((tensor C).map g₀ ≫ κ₀) ((tensor C).map g₁ ≫ κ₁)
            ((tensor C).map g₂ ≫ κ₂) a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫
          (δ (tensor C) A₁ A₂ ▷ a ⊗ₘ δ (tensor C) B₁ B₂ ▷ b)) ≫
          ((μ (tensor C) A₁ A₂ ≫ (tensor C).map gA) ▷ a ⊗ₘ
            (μ (tensor C) B₁ B₂ ≫ (tensor C).map gB) ▷ b) =
      Z' ◁ openVertex (n ≫ (gR ⊗ₘ (g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))))) κ₀ κ₁ κ₂ a b ≫
        (α_ _ _ _).inv ≫ e' ▷ _ ≫ (λ_ _).hom := by
  rw [openVertex_map]
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight,
    Functor.Monoidal.δ_μ_assoc]
  generalize openVertex n _ _ _ a b = f
  generalize ((tensor C).map gA ▷ a ⊗ₘ (tensor C).map gB ▷ b) = G
  calc
    _ = Z' ◁ f ≫ (α_ _ _ _).inv ≫ (q ▷ (tensor C).obj R ≫ e) ▷ _ ≫ (λ_ _).hom ≫ G := by
      rw [← whisker_exchange_assoc, comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
    _ = Z' ◁ f ≫ (α_ _ _ _).inv ≫ (Z' ◁ (tensor C).map gR ≫ e') ▷ _ ≫ (λ_ _).hom ≫ G := by
      rw [h]
    _ = _ := by
      rw [tensorHom_def ((tensor C).map gR) G]
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
        associator_inv_naturality_middle_assoc]

/-- Caps nested outside the functor to one object, restricted to sheeted words inside it. -/
theorem nested_tensor_restrict {W W' R' Wc Rc : C × C} (p : Wc ⟶ W' ⊗ W) (g : R ⊗ R' ⟶ Rc)
    (c : W ⊗ R ⟶ 𝟙_ (C × C)) (c' : W' ⊗ R' ⟶ 𝟙_ (C × C)) (c'' : Wc ⊗ Rc ⟶ 𝟙_ (C × C))
    (h : p ▷ (R ⊗ R') ≫ (α_ W' W (R ⊗ R')).hom ≫
      W' ◁ ((α_ W R R').inv ≫ c ▷ R' ≫ (λ_ R').hom) ≫ c' = Wc ◁ g ≫ c'') :
    ((tensor C).map p ≫ δ (tensor C) W' W) ▷ (tensor C).obj (R ⊗ R') ≫
        (((tensor C).obj W' ⊗ (tensor C).obj W) ◁ δ (tensor C) R R' ≫ (α_ _ _ _).hom ≫
          (tensor C).obj W' ◁ ((α_ _ _ _).inv ≫
            (μ (tensor C) W R ≫ (tensor C).map c ≫ η (tensor C)) ▷ _ ≫ (λ_ _).hom) ≫
          μ (tensor C) W' R' ≫ (tensor C).map c' ≫ η (tensor C)) =
      (tensor C).obj Wc ◁ (tensor C).map g ≫
        μ (tensor C) Wc Rc ≫ (tensor C).map c'' ≫ η (tensor C) := by
  rw [← nested_tensor, comp_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc (δ (tensor C) W' W), Functor.Monoidal.δ_μ, id_whiskerRight,
    Category.id_comp, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    h]

/-- Nested caps restricted to one word, from the caps layer by layer. -/
theorem restrict_nested_caps {W W' L L' Wc Lc : C} (q : Wc ⟶ W ⊗ W') (n : W ⊗ L ⟶ 𝟙_ C)
    (n' : W' ⊗ L' ⟶ 𝟙_ C) (Q : L ⊗ L' ⟶ Lc) (nc : Wc ⊗ Lc ⟶ 𝟙_ C)
    (h : q ▷ (L ⊗ L') ≫ tensorδ W L W' L' ≫ (n ⊗ₘ n') ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
      Wc ◁ Q ≫ nc) :
    q ▷ (L' ⊗ L) ≫ (α_ W W' (L' ⊗ L)).hom ≫
        W ◁ ((α_ W' L' L).inv ≫ n' ▷ L ≫ (λ_ L).hom) ≫ n =
      Wc ◁ ((β_ L L').inv ≫ Q) ≫ nc := by
  rw [nested_eq_layers, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← h, Category.comp_id]

omit [BraidedCategory C] in
/-- Two created words, each read in parts, and merged. -/
theorem tensor_comp_merge {X Y X' Y' P Q W : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) (a : X ⟶ X')
    (b : Y ⟶ Y') (m : X' ⊗ Y' ⟶ P) (k : P ⟶ W) (w : X ⊗ Y ⟶ Q) (z : Q ⟶ W)
    (h : (a ⊗ₘ b) ≫ m ≫ k = w ≫ z) :
    (λ_ (𝟙_ C)).inv ≫ ((f ≫ a) ⊗ₘ (g ≫ b)) ≫ m ≫ k =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ w ≫ z := by
  rw [← tensorHom_comp_tensorHom_assoc, h]

variable [Preadditive C] [MonoidalPreadditive C]

/-- An open vertex is linear in its three caps. -/
theorem openVertex_sum {ι₀ ι₁ ι₂ : Type*} (S₀ : Finset ι₀) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (f₀ : ι₀ → ((tensor C).obj K₀ ⟶ 𝟙_ C)) (f₁ : ι₁ → ((tensor C).obj K₁ ⟶ 𝟙_ C))
    (f₂ : ι₂ → ((tensor C).obj K₂ ⟶ 𝟙_ C)) (a b : C) :
    openVertex n (∑ i ∈ S₀, f₀ i) (∑ j ∈ S₁, f₁ j) (∑ k ∈ S₂, f₂ k) a b =
      ∑ i ∈ S₀, ∑ j ∈ S₁, ∑ k ∈ S₂, openVertex n (f₀ i) (f₁ j) (f₂ k) a b := by
  simp only [openVertex, vertexBody, capFirst, capLast, sum_whiskerRight, whiskerLeft_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    Finset.sum_comm)

/-- A capped open vertex is linear in the caps of its corners. -/
theorem openVertex_capped_sum {ι₀ ι₁ ι₂ : Type*} (S₀ : Finset ι₀) (S₁ : Finset ι₁)
    (S₂ : Finset ι₂) {n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))}
    {κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C} {κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C}
    {κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C} {f₀ : ι₀ → ((tensor C).obj K₀ ⟶ 𝟙_ C)}
    {f₁ : ι₁ → ((tensor C).obj K₁ ⟶ 𝟙_ C)} {f₂ : ι₂ → ((tensor C).obj K₂ ⟶ 𝟙_ C)}
    (h₀ : κ₀ = ∑ i ∈ S₀, f₀ i) (h₁ : κ₁ = ∑ j ∈ S₁, f₁ j) (h₂ : κ₂ = ∑ k ∈ S₂, f₂ k)
    {Z X : C} {a b : C} (e : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C)
    (G : ((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b) ⟶ X) :
    (Z ◁ openVertex n κ₀ κ₁ κ₂ a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫ G =
      ∑ i ∈ S₀, ∑ j ∈ S₁, ∑ k ∈ S₂,
        (Z ◁ openVertex n (f₀ i) (f₁ j) (f₂ k) a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫ G := by
  rw [h₀, h₁, h₂, openVertex_sum]
  simp only [whiskerLeft_sum, Preadditive.sum_comp]

/-- An open vertex with no word in one sheet vanishes. -/
theorem openVertex_eq_zero (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (hn : n.1 = 0 ∨ n.2 = 0) (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) : openVertex n κ₀ κ₁ κ₂ a b = 0 := by
  have h : (tensor C).map n = 0 := by
    change n.1 ⊗ₘ n.2 = 0
    rcases hn with h | h <;> simp [h]
  simp only [openVertex, create, h, Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp]

end Generic

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} [BraidedCategory T.Obj]
  {α : Type w} {s t : M} (ch : α → Σ u, T.V t s u) (dir : α → Bool)

omit [BraidedCategory T.Obj] in
/-- Morphisms at the points of a concatenation act block by block. -/
theorem mapWord_append {obj obj' : α → T.Obj} (g : ∀ a, obj a ⟶ obj' a) :
    ∀ l₁ l₂ : List α, mapWord g (l₁ ++ l₂) ≫ (appendIso obj' l₁ l₂).hom =
      (appendIso obj l₁ l₂).hom ≫ (mapWord g l₁ ⊗ₘ mapWord g l₂)
  | [], l => by
    change mapWord g l ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 (𝟙_ T.Obj) ⊗ₘ mapWord g l)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | a :: l₁, l₂ => by
    change (g a ⊗ₘ mapWord g (l₁ ++ l₂)) ≫ _ ◁ (appendIso obj' l₁ l₂).hom ≫ (α_ _ _ _).inv =
      (_ ◁ (appendIso obj l₁ l₂).hom ≫ (α_ _ _ _).inv) ≫
        ((g a ⊗ₘ mapWord g l₁) ⊗ₘ mapWord g l₂)
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, mapWord_append g l₁ l₂, Category.comp_id,
      Category.assoc, ← associator_inv_naturality, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Two layers in channels, read in the first block and the rest. -/
theorem wordChannel_append (l₁ l₂ : List α) {L L' W : T.Obj}
    (i : wordObj (fun a => pointObj T (s, dir a)) l₂ ⟶ L)
    (j : wordObj (fun a => pointObj T (t, dir a)) l₂ ⟶ L')
    (k : wordObj (fun a => pointObj T ((ch a).1, dir a)) l₂ ⟶ W) (m : L ⊗ L' ⟶ W)
    (hm : wordChannel ch dir l₂ ≫ k = (i ⊗ₘ j) ≫ m) :
    wordChannel ch dir (l₁ ++ l₂) ≫ (appendIso _ l₁ l₂).hom ≫ _ ◁ k =
      (((appendIso _ l₁ l₂).hom ≫ _ ◁ i) ⊗ₘ ((appendIso _ l₁ l₂).hom ≫ _ ◁ j)) ≫
        tensorμ _ L _ L' ≫ (wordChannel ch dir l₁ ⊗ₘ m) := by
  simp only [wordChannel, Category.assoc]
  rw [reassoc_of% mapWord_append (fun a => pointChannel (ch a) (dir a)) l₁ l₂,
    ← Category.assoc (wordProduct _ _ _), wordProduct_append]
  simp only [Category.assoc, ← id_tensorHom]
  rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc]
  simp only [tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom_id, Category.id_comp,
    Category.assoc, hm.symm, wordChannel]

/-- **Two layers of six sides in channels.** The crossings of two words of six sides followed by
the channels of the sides are the channels of the whole word. -/
theorem wordChannel_sixShuffle (w₀ w₁ w₂ w₃ w₄ w₅ : List α) :
    ((sixSplit (fun a => pointObj T (s, dir a)) w₀ w₁ w₂ w₃ w₄ w₅) ⊗ₘ
        (sixSplit (fun a => pointObj T (t, dir a)) w₀ w₁ w₂ w₃ w₄ w₅)) ≫
      sixShuffle _ _ _ _ _ _ _ _ _ _ _ _ ≫
        (((β_ _ _).inv ≫ wordChannel ch dir w₀) ⊗ₘ (wordChannel ch dir w₁ ⊗ₘ
          (wordChannel ch dir w₂ ⊗ₘ (wordChannel ch dir w₃ ⊗ₘ
            (wordChannel ch dir w₄ ⊗ₘ wordChannel ch dir w₅))))) =
      wordChannel ch dir (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) ≫
        sixSplit (fun a => pointObj T ((ch a).1, dir a)) w₀ w₁ w₂ w₃ w₄ w₅ := by
  have e₄ : wordChannel ch dir (w₄ ++ w₅) ≫ (appendIso _ w₄ w₅).hom =
      ((appendIso _ w₄ w₅).hom ⊗ₘ (appendIso _ w₄ w₅).hom) ≫
        tensorμ _ _ _ _ ≫ (wordChannel ch dir w₄ ⊗ₘ wordChannel ch dir w₅) := by
    simpa using wordChannel_append ch dir w₄ w₅ (𝟙 _) (𝟙 _) (𝟙 _) (wordChannel ch dir w₅)
      (by simp)
  have e₀ := wordChannel_append ch dir w₀ _ _ _ _ _ (wordChannel_append ch dir w₁ _ _ _ _ _
    (wordChannel_append ch dir w₂ _ _ _ _ _ (wordChannel_append ch dir w₃ _ _ _ _ _ e₄)))
  rw [sixShuffle_comp]
  exact e₀.symm

end LatticeConjectures.Modular
