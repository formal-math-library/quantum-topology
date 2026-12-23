/-
A corner of a visit in an open vertex under construction.
-/
import Canon.Lemmas.LatticeConjectures.Modular.SheetState
import Canon.Lemmas.LatticeConjectures.Modular.VisitCorner

/-!
# A corner of a visit in an open vertex under construction

An open vertex with the end of a visit in front of the legs is read with the end as the string.
Where the end changes its sheet at a corner, the new pair goes from the place of the end past the
sides before the corner and joins the points of the corner.

## Main definitions

* `LatticeConjectures.Modular.frontVertex`: the vertex read with the end as the string.

## Main results

* `frontVertex_corner₀`, `frontVertex_corner₁`, `frontVertex_corner₂`: the corners.
* `pushPast_trans`, `pushInto_trans`: insertions read in coarser parts.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal BraidSlide

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An insertion past a part, the rest read in further parts. -/
theorem pushPast_trans {Y W W₁ R V V' U U' : C} (a : W ≅ R ⊗ V) (φ : V ≅ U) (h : Y ⊗ U ⟶ U')
    (b : W₁ ≅ R ⊗ V') (φ' : V' ≅ U') :
    pushPast (a ≪≫ whiskerLeftIso R φ) h (b ≪≫ whiskerLeftIso R φ') =
      pushPast a (Y ◁ φ.hom ≫ h ≫ φ'.inv) b := by
  simp only [pushPast, Iso.trans_hom, whiskerLeftIso_hom, Iso.trans_inv, whiskerLeftIso_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

omit [BraidedCategory C] in
/-- An insertion into a part, the rest read in further parts. -/
theorem pushInto_trans {Y W W₁ R R' V U : C} (a : W ≅ R ⊗ V) (φ : V ≅ U) (h : Y ⊗ R ⟶ R')
    (b : W₁ ≅ R' ⊗ V) :
    pushInto (a ≪≫ whiskerLeftIso R φ) h (b ≪≫ whiskerLeftIso R' φ) = pushInto a h b := by
  simp only [pushInto, Iso.trans_hom, whiskerLeftIso_hom, Iso.trans_inv, whiskerLeftIso_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc R', Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {R q q' K₀ K₀' A K₁ K₁' B K₂ K₂' k : C × C} {S : C}

/-- A change of a cap at a gap is natural in what stands behind the gap's first object. -/
theorem capGap_naturality_right (κ : (tensor C).obj k ⟶ 𝟙_ C) (g : ℕ) (a : C) {b b' : C}
    (f : b ⟶ b') :
    (tensor C).obj k ◁ a ◁ f ≫ capGap κ g a b' = capGap κ g a b ≫ a ◁ f := by
  match g with
  | 0 =>
    simp only [capGap]
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  | 1 =>
    simp only [capGap]
    rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]
  | _ + 2 => exact capBehind_naturality κ (a ◁ f)

/-- An open vertex with the end in front of the legs, the end read as the string `S` and the word
of the legs as a word of two letters. -/
def frontVertex (e : (tensor C).obj q ≅ S)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    a ⊗ b ⟶ (tensor C).obj R ⊗
      (S ⊗ (((tensor C).obj A ⊗ a) ⊗ (((tensor C).obj B ⊗ b) ⊗ 𝟙_ C))) :=
  markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁ (e.hom ▷ _ ≫ S ◁ (_ ◁ (ρ_ _).inv))

/-- A change of the sides behind the end, the bodies of the vertices changed alike. -/
theorem markedVertex_map {K₀' A' K₁' B' K₂' : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (f : K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))) ⟶ K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂'))))
    (κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C) (a b : C) :
    markedVertex (n ≫ R ◁ q ◁ f) κ₀' κ₁' κ₂' a b =
      create n (a ⊗ b) ≫ split R _ (a ⊗ b) ≫ (tensor C).obj R ◁ (split q _ (a ⊗ b) ≫
        (tensor C).obj q ◁ ((tensor C).map f ▷ (a ⊗ b) ≫
          vertexBody κ₀' A' κ₁' B' κ₂' a b)) := by
  rw [markedVertex, create_map, Category.assoc, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- A word crosses a product as it crosses the two factors in turn. -/
theorem crossing_tensor_hom (p x w : C × C) :
    (crossing p (x ⊗ w)).hom = (shift p x w).hom ≫ x ◁ (crossing p w).hom ≫ (α_ x w p).inv := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨w₁, w₂⟩ := w
  refine Prod.ext ?_ ?_
  · change (β_ (x₁ ⊗ w₁) p₁).inv = ((α_ p₁ x₁ w₁).inv ≫ (β_ x₁ p₁).inv ▷ w₁ ≫
      (α_ x₁ p₁ w₁).hom) ≫ x₁ ◁ (β_ w₁ p₁).inv ≫ (α_ x₁ w₁ p₁).inv
    simp [BraidedCategory.braiding_tensor_left_inv]
  · change (β_ p₂ (x₂ ⊗ w₂)).hom = ((α_ p₂ x₂ w₂).inv ≫ (β_ p₂ x₂).hom ▷ w₂ ≫
      (α_ x₂ p₂ w₂).hom) ≫ x₂ ◁ (β_ p₂ w₂).hom ≫ (α_ x₂ w₂ p₂).inv
    simp [BraidedCategory.braiding_tensor_right_hom]

/-- The end passes the sides before the last corner one after another. -/
theorem crossing_comp_wordAppend (K₀ A K₁ B K₂ p : C × C) :
    (crossing p (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))).hom ≫ wordAppend K₀ A K₁ B K₂ p =
      (shift p K₀ _).hom ≫ K₀ ◁ ((shift p A _).hom ≫ A ◁ ((shift p K₁ _).hom ≫
        K₁ ◁ ((shift p B K₂).hom ≫ B ◁ (crossing p K₂).hom))) := by
  rw [crossing_tensor_hom, crossing_tensor_hom, crossing_tensor_hom, crossing_tensor_hom]
  simp only [wordAppend, Category.assoc]
  monoidal

/-- A change of sheet in front of the word of two letters is a step of the end. -/
theorem frontVertex_step (e : (tensor C).obj q ≅ S) (e' : (tensor C).obj q' ≅ S) (ι : q ⟶ q' ⊗ k)
    (κ : (tensor C).obj k ⟶ 𝟙_ C) {o o' : Bool}
    (h : ∀ x : C, e.inv ▷ x ≫ (tensor C).map ι ▷ x ≫ split q' k x ≫
        (tensor C).obj q' ◁ capBehind κ x ≫ e'.hom ▷ x =
      (BraidSlide.crossing o S x).hom ≫ (BraidSlide.crossing o' S x).inv)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) {g : ℕ} (hg : g ≤ 2) :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((place o S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] g).hom ≫
          (place o' S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] g).inv) =
      (markedVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
          ((tensor C).map ι ▷ _ ≫ split q' k _ ≫ (tensor C).obj q' ◁ capGap κ g _ _)) ≫
        (tensor C).obj R ◁ (e'.hom ▷ _ ≫ S ◁ (_ ◁ (ρ_ _).inv)) := by
  rw [← place_comp_place_inv ι κ e e' h _ _ hg, frontVertex, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc,
    whisker_exchange_assoc, split_naturality_assoc, ← whiskerLeft_comp_assoc,
    capGap_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange]

variable (e : (tensor C).obj q ≅ S) (e' : (tensor C).obj q' ≅ S) (ι : q ⟶ q' ⊗ k)
  (κ : (tensor C).obj k ⟶ 𝟙_ C) {o o' : Bool}
  (h : ∀ x : C, e.inv ▷ x ≫ (tensor C).map ι ▷ x ≫ split q' k x ≫
      (tensor C).obj q' ◁ capBehind κ x ≫ e'.hom ▷ x =
    (BraidSlide.crossing o S x).hom ≫ (BraidSlide.crossing o' S x).inv)
  (n : 𝟙_ (C × C) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))))
  (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
  (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C)
include h

/-- A corner before both legs, the pair joined to its points by `G`. -/
theorem frontVertex_corner₀ (G : k ⊗ K₀ ⟶ K₀') {κ' : (tensor C).obj K₀' ⟶ 𝟙_ C}
    (hG : (tensor C).map G ≫ κ' = pairCap κ κ₀) :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((place o S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 0).hom ≫
          (place o' S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 0).inv) =
      frontVertex e' (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫
        q' ◁ ((α_ k K₀ _).inv ≫ G ▷ _))) κ' κ₁ κ₂ a b := by
  rw [frontVertex_step e e' ι κ h n κ₀ κ₁ κ₂ a b (by omega : 0 ≤ 2), markedVertex_step₀,
    frontVertex, ← hG]
  congr 1
  have hn : n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((α_ k K₀ _).inv ≫ G ▷ _)) =
      (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ (α_ k K₀ _).inv)) ≫ R ◁ q' ◁ G ▷ _ := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hn, markedVertex_map, markedVertex]
  congr 4
  rw [vertexBody, vertexBody, ← tensorHom_id G, capFirst_map_assoc]
  simp

/-- A corner between the legs, the pair joined to its points by `G`. -/
theorem frontVertex_corner₁ (G : k ⊗ K₁ ⟶ K₁') {κ' : (tensor C).obj K₁' ⟶ 𝟙_ C}
    (hG : (tensor C).map G ≫ κ' = pairCap κ κ₁) :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((place o S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 1).hom ≫
          (place o' S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 1).inv) =
      frontVertex e' (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
        K₀ ◁ ((shift k A _).hom ≫ A ◁ ((α_ k K₁ _).inv ≫ G ▷ _))))) κ₀ κ' κ₂ a b := by
  rw [frontVertex_step e e' ι κ h n κ₀ κ₁ κ₂ a b (by omega : 1 ≤ 2), markedVertex_step₁,
    frontVertex, ← hG]
  congr 1
  have hn : n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
      K₀ ◁ ((shift k A _).hom ≫ A ◁ ((α_ k K₁ _).inv ≫ G ▷ _)))) =
      (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
        K₀ ◁ ((shift k A _).hom ≫ A ◁ (α_ k K₁ _).inv)))) ≫ R ◁ q' ◁ K₀ ◁ A ◁ G ▷ _ := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hn, markedVertex_map, markedVertex]
  congr 4
  rw [vertexBody, vertexBody, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_id G, capFirst_map_assoc]
  simp

/-- A corner behind both legs, the pair joined to its points by `G`. -/
theorem frontVertex_corner₂ (G : k ⊗ K₂ ⟶ K₂') {κ' : (tensor C).obj K₂' ⟶ 𝟙_ C}
    (hG : (tensor C).map G ≫ κ' = pairCap κ κ₂) :
    frontVertex e n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((place o S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 2).hom ≫
          (place o' S [(tensor C).obj A ⊗ a, (tensor C).obj B ⊗ b] 2).inv) =
      frontVertex e' (n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
        K₀ ◁ ((shift k A _).hom ≫ A ◁ ((shift k K₁ _).hom ≫ K₁ ◁ ((shift k B K₂).hom ≫
          B ◁ G)))))) κ₀ κ₁ κ' a b := by
  rw [frontVertex_step e e' ι κ h n κ₀ κ₁ κ₂ a b (by omega : 2 ≤ 2), markedVertex_step₂,
    frontVertex, reassoc_of% crossing_comp_wordAppend K₀ A K₁ B K₂ k]
  congr 1
  let P : k ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⟶ K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ (k ⊗ K₂)))) :=
    (shift k K₀ _).hom ≫ K₀ ◁ ((shift k A _).hom ≫ A ◁ ((shift k K₁ _).hom ≫
      K₁ ◁ (shift k B K₂).hom))
  let n₁ := n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ P)
  rw [show n ≫ R ◁ (ι ▷ _ ≫ (α_ q' k _).hom ≫ q' ◁ ((shift k K₀ _).hom ≫
        K₀ ◁ ((shift k A _).hom ≫ A ◁ ((shift k K₁ _).hom ≫ K₁ ◁ ((shift k B K₂).hom ≫
          B ◁ G))))) = n₁ ≫ R ◁ q' ◁ K₀ ◁ A ◁ K₁ ◁ B ◁ G by
      simp only [n₁, P, MonoidalCategory.whiskerLeft_comp, Category.assoc]]
  refine Eq.trans (congrArg (markedVertex · κ₀ κ₁ (pairCap κ κ₂) a b)
    (show _ = n₁ ≫ R ◁ q' ◁ K₀ ◁ A ◁ K₁ ◁ B ◁ ((crossing k K₂).hom ≫ (crossing K₂ k).hom) by
      simp only [n₁, P, MonoidalCategory.whiskerLeft_comp, Category.assoc])) ?_
  rw [markedVertex_map, markedVertex_map]
  congr 4
  simp only [vertexBody, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← id_tensorHom B, capLast_map, Functor.map_id,
    id_whiskerRight, Category.comp_id, hG, Functor.map_comp, Category.assoc, map_crossing_pairCap]

end LatticeConjectures.Modular
