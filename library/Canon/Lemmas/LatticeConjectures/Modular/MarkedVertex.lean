/-
Open vertices with a string waiting in front of the legs.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenComposeEdge
import Canon.Lemmas.LatticeConjectures.Modular.ShuffleCaps

/-!
# Open vertices with a string in front of the legs

An open vertex under construction has besides its root side `R` a word `q` in front of the legs,
the end of the string that still moves. The end goes on by creating a pair `k` and a new end `q'`:
the pair is capped at one of the three gaps between the legs and joins the corner of that gap.
The end stops on a leg, where it joins the bundle of the leg, or on the root.

## Main definitions

* `LatticeConjectures.Modular.capGap`: a word capped at a gap between two objects.
* `LatticeConjectures.Modular.markedVertex`: an open vertex with a word in front of the legs.

## Main results

* `markedVertex_step₀`, `markedVertex_step₁`, `markedVertex_step₂`: the end goes on.
* `markedVertex_firstLeg`, `markedVertex_secondLeg`, `markedVertex_root`: the end stops.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q q' k k' R K₀ A K₁ B K₂ : C × C}

/-- A word is capped at the gap `g` between two objects: before both, between them or behind
both. -/
def capGap (κ : (tensor C).obj k ⟶ 𝟙_ C) : ℕ → ∀ a b : C, (tensor C).obj k ⊗ (a ⊗ b) ⟶ a ⊗ b
  | 0, a, b => κ ▷ (a ⊗ b) ≫ (λ_ _).hom
  | 1, a, b => (α_ _ a b).inv ≫ capBehind κ a ▷ b
  | _ + 2, a, b => capBehind κ (a ⊗ b)

/-- A cap before two bodies joins the first corner. -/
@[reassoc]
theorem split_capGap_zero (κ : (tensor C).obj k ⟶ 𝟙_ C) (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    split k (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b) ≫
        (tensor C).obj k ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫ capGap κ 0 _ _ =
      (tensor C).map (α_ k K₀ _).inv ▷ (a ⊗ b) ≫
        vertexBody (pairCap κ κ₀) A κ₁ B κ₂ a b := by
  rw [capGap, whiskerLeft_cap, ← Category.assoc, ← Category.assoc, Category.assoc (split _ _ _),
    show split k _ (a ⊗ b) ≫ κ ▷ _ ≫ (λ_ _).hom = capFirst κ _ (a ⊗ b) from rfl, vertexBody,
    vertexBody, capFirst_pairCap_assoc]

/-- A cap between two legs joins the second corner. -/
@[reassoc]
theorem split_capGap_one (κ : (tensor C).obj k ⟶ 𝟙_ C) (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    split k (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b) ≫
        (tensor C).obj k ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫ capGap κ 1 _ _ =
      (tensor C).map ((shift k K₀ _).hom ≫
          K₀ ◁ ((shift k A _).hom ≫ A ◁ (α_ k K₁ (B ⊗ K₂)).inv)) ▷ (a ⊗ b) ≫
        vertexBody κ₀ A (pairCap κ κ₁) B κ₂ a b := by
  have nat : ∀ {x z z' : C} (g : z ⟶ z'),
      (tensor C).obj k ◁ x ◁ g ≫ capGap κ 1 x z' = capGap κ 1 x z ≫ x ◁ g := fun g => by
    rw [capGap, capGap, associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]
  have hpass : split k (A ⊗ (K₁ ⊗ (B ⊗ K₂))) (a ⊗ b) ≫
      (tensor C).obj k ◁ passFirst A (K₁ ⊗ (B ⊗ K₂)) a b ≫ capGap κ 1 _ _ =
      (tensor C).map (shift k A _).hom ▷ (a ⊗ b) ≫ passFirst A (k ⊗ (K₁ ⊗ (B ⊗ K₂))) a b ≫
        _ ◁ capFirst κ (K₁ ⊗ (B ⊗ K₂)) b := by
    have behind : ∀ z : C,
        (α_ ((tensor C).obj k) a z).inv ≫ capBehind κ a ▷ z =
          pass k a z ≫ a ◁ (κ ▷ z ≫ (λ_ z).hom) := fun z => by
      rw [capBehind, pass]; monoidal
    have gap : ∀ z : C, (tensor C).obj k ◁ (α_ ((tensor C).obj A) a z).inv ≫
          capGap κ 1 ((tensor C).obj A ⊗ a) z =
        pass k ((tensor C).obj A) (a ⊗ z) ≫
          (tensor C).obj A ◁ (pass k a z ≫ a ◁ (κ ▷ z ≫ (λ_ z).hom)) ≫ (α_ _ a z).inv :=
        fun z => by
      rw [capGap, capBehind_tensor, ← behind, pass, pass]
      monoidal
    rw [passFirst_eq, passFirst_eq, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, gap,
      pass_naturality_right_assoc, ← reassoc_of% split_shift k A (K₁ ⊗ (B ⊗ K₂)) (a ⊗ b)]
    simp only [Category.assoc, ← whiskerLeft_comp_assoc]
    rw [← pass_split_assoc, capFirst, ← MonoidalCategory.whiskerLeft_comp a,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]
  calc
    _ = (tensor C).map (shift k K₀ _).hom ▷ (a ⊗ b) ≫
        capFirst κ₀ (k ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b) ≫
        (split k (A ⊗ (K₁ ⊗ (B ⊗ K₂))) (a ⊗ b) ≫
          (tensor C).obj k ◁ passFirst A (K₁ ⊗ (B ⊗ K₂)) a b ≫ capGap κ 1 _ _) ≫
        _ ◁ (capFirst κ₁ _ b ≫ capLast B κ₂ b) := by
      rw [vertexBody]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, split_comp_capFirst_assoc]
      rw [nat, reassoc_of% nat (x := (tensor C).obj A ⊗ a) (capFirst κ₁ _ b)]
    _ = _ := by
      rw [hpass, vertexBody, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← capFirst_pairCap_assoc, Functor.map_comp, comp_whiskerRight, Category.assoc,
        capFirst_whiskerLeft_assoc, Functor.map_comp, comp_whiskerRight, Category.assoc,
        passFirst_whiskerLeft_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp]

/-- A cap behind both legs joins the last corner. -/
@[reassoc]
theorem split_capGap_two (κ : (tensor C).obj k ⟶ 𝟙_ C) (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    split k (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b) ≫
        (tensor C).obj k ◁ vertexBody κ₀ A κ₁ B κ₂ a b ≫ capGap κ 2 _ _ =
      (tensor C).map ((crossing k _).hom ≫ wordAppend K₀ A K₁ B K₂ k ≫
          K₀ ◁ (A ◁ (K₁ ◁ (B ◁ (crossing K₂ k).hom)))) ▷ (a ⊗ b) ≫
        vertexBody κ₀ A κ₁ B (pairCap κ κ₂) a b := by
  have hmap : (tensor C).map (K₀ ◁ (A ◁ (K₁ ◁ (B ◁ (crossing K₂ k).hom)))) ▷ (a ⊗ b) ≫
      vertexBody κ₀ A κ₁ B (pairCap κ κ₂) a b =
        vertexBody κ₀ A κ₁ B (pairCap κ₂ κ) a b := by
    rw [vertexBody, vertexBody, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
      ← whiskerLeft_comp, capFirst_whiskerLeft_assoc, ← id_tensorHom B (crossing K₂ k).hom,
      capLast_map, Functor.map_id, id_whiskerRight, Category.comp_id, map_crossing_pairCap]
  rw [capGap, capBehind_naturality, capBehind_tensor]
  simp only [Category.assoc]
  rw [← split_crossing_assoc, vertexBody_append, ← hmap]
  simp only [Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- An open vertex with the word `q` in front of the legs. -/
def markedVertex (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    a ⊗ b ⟶ (tensor C).obj R ⊗
      ((tensor C).obj q ⊗ (((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b))) :=
  create n (a ⊗ b) ≫ split R _ (a ⊗ b) ≫
    (tensor C).obj R ◁ (split q _ (a ⊗ b) ≫ (tensor C).obj q ◁ vertexBody κ₀ A κ₁ B κ₂ a b)

/-- A new end and a pair created out of the old end. -/
@[reassoc]
theorem split_comp_insert (ι : q ⟶ q' ⊗ k) {W : C × C} {c d : C}
    (body : (tensor C).obj W ⊗ c ⟶ d) :
    split q W c ≫ (tensor C).obj q ◁ body ≫ (tensor C).map ι ▷ d ≫ split q' k d =
      (tensor C).map (ι ▷ W ≫ (α_ q' k W).hom) ▷ c ≫ split q' (k ⊗ W) c ≫
        (tensor C).obj q' ◁ (split k W c ≫ (tensor C).obj k ◁ body) := by
  rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
    comp_whiskerRight, Category.assoc, split_assoc_assoc, ← tensorHom_id ι W, split_map_assoc,
    Functor.map_id, id_whiskerRight, tensorHom_id]
  simp only [← split_naturality]

/-- The end goes on through the gap before both legs. -/
theorem markedVertex_step₀ (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (ι : q ⟶ q' ⊗ k) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((tensor C).map ι ▷ _ ≫ split q' k _ ≫ (tensor C).obj q' ◁ capGap κ 0 _ _) =
      markedVertex (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ (α_ k K₀ _).inv))
        (pairCap κ κ₀) κ₁ κ₂ a b := by
  rw [markedVertex, markedVertex, create_map, Category.assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [Category.assoc, split_comp_insert_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_capGap_zero]
  simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_whiskerLeft_assoc]

/-- The end goes on through the gap between the legs. -/
theorem markedVertex_step₁ (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (ι : q ⟶ q' ⊗ k) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((tensor C).map ι ▷ _ ≫ split q' k _ ≫ (tensor C).obj q' ◁ capGap κ 1 _ _) =
      markedVertex (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
          K₀ ◁ ((shift k A _).hom ≫ A ◁ (α_ k K₁ (B ⊗ K₂)).inv))))
        κ₀ (pairCap κ κ₁) κ₂ a b := by
  rw [markedVertex, markedVertex, create_map, Category.assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [Category.assoc, split_comp_insert_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_capGap_one]
  simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_whiskerLeft_assoc]

/-- The end goes on through the gap behind the legs. -/
theorem markedVertex_step₂ (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (ι : q ⟶ q' ⊗ k) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((tensor C).map ι ▷ _ ≫ split q' k _ ≫ (tensor C).obj q' ◁ capGap κ 2 _ _) =
      markedVertex (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((crossing k _).hom ≫
          wordAppend K₀ A K₁ B K₂ k ≫ K₀ ◁ (A ◁ (K₁ ◁ (B ◁ (crossing K₂ k).hom))))))
        κ₀ κ₁ (pairCap κ κ₂) a b := by
  rw [markedVertex, markedVertex, create_map, Category.assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [Category.assoc, split_comp_insert_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_capGap_two]
  simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, split_whiskerLeft_assoc]

/-- The end stops on the first leg, outside its bundle. -/
theorem markedVertex_firstLeg (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ (α_ _ _ _).inv =
      openVertex (n ≫ R ◁ ((shift q K₀ _).hom ≫ K₀ ◁ (α_ q A _).inv)) κ₀ κ₁ κ₂ a b ≫
        (tensor C).obj R ◁ (split q A a ▷ _) := by
  rw [markedVertex, openVertex, create_map]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [split_whiskerLeft_assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [vertexBody, vertexBody, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    split_comp_capFirst_assoc, associator_inv_naturality_right, passFirst_assoc_assoc,
    ← whisker_exchange]
  simp only [Functor.map_comp, comp_whiskerRight, Category.assoc, capFirst_whiskerLeft_assoc]

/-- The end stops on the second leg, outside its bundle. -/
theorem markedVertex_secondLeg (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b ≫
        (tensor C).obj R ◁ pass q _ _ =
      openVertex (n ≫ R ◁ ((shift q K₀ _).hom ≫ K₀ ◁ ((shift q A _).hom ≫
          A ◁ ((shift q K₁ _).hom ≫ K₁ ◁ (α_ q B K₂).inv)))) κ₀ κ₁ κ₂ a b ≫
        (tensor C).obj R ◁ (_ ◁ split q B b) := by
  rw [markedVertex, openVertex, create_map]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [split_whiskerLeft_assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  have hleg : split q (K₁ ⊗ (B ⊗ K₂)) b ≫
      (tensor C).obj q ◁ (capFirst κ₁ _ b ≫ capLast B κ₂ b) =
      (tensor C).map ((shift q K₁ _).hom ≫ K₁ ◁ (α_ q B K₂).inv) ▷ b ≫
        capFirst κ₁ _ b ≫ capLast (q ⊗ B) κ₂ b ≫ split q B b := by
    rw [MonoidalCategory.whiskerLeft_comp, split_comp_capFirst_assoc, capLast_assoc]
    simp only [Functor.map_comp, comp_whiskerRight, Category.assoc, capFirst_whiskerLeft_assoc]
  have hpass : split q (A ⊗ (K₁ ⊗ (B ⊗ K₂))) (a ⊗ b) ≫
      (tensor C).obj q ◁ passFirst A _ a b ≫ pass q _ _ =
      (tensor C).map (shift q A _).hom ▷ (a ⊗ b) ≫ passFirst A _ a b ≫
        _ ◁ split q (K₁ ⊗ (B ⊗ K₂)) b := by
    have gap : ∀ z : C, (tensor C).obj q ◁ (α_ ((tensor C).obj A) a z).inv ≫
          pass q ((tensor C).obj A ⊗ a) z =
        pass q ((tensor C).obj A) (a ⊗ z) ≫ (tensor C).obj A ◁ pass q a z ≫ (α_ _ a _).inv :=
        fun z => by
      rw [pass_tensor, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    rw [passFirst_eq, passFirst_eq, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, gap,
      pass_naturality_right_assoc, ← reassoc_of% split_shift q A (K₁ ⊗ (B ⊗ K₂)) (a ⊗ b)]
    simp only [Category.assoc, ← whiskerLeft_comp_assoc]
    rw [← pass_split, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right]
  rw [vertexBody, vertexBody, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    split_comp_capFirst_assoc, pass_naturality_right, reassoc_of% hpass, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    hleg]
  simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
    whiskerLeft_capFirst_whiskerLeft_assoc]

/-- The end stops on the root. -/
theorem markedVertex_root (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    markedVertex n κ₀ κ₁ κ₂ a b =
      openVertex (n ≫ (α_ R q _).inv) κ₀ κ₁ κ₂ a b ≫ split R q _ := by
  rw [markedVertex, openVertex, create_map, Category.assoc, Category.assoc, Category.assoc,
    split_naturality, split_assoc_inv_assoc, ← MonoidalCategory.whiskerLeft_comp]

end LatticeConjectures.Modular
