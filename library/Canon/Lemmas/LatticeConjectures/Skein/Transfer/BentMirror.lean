/-
A bent mirrored vertex as cups, lanes and caps.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.BentVertex
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.OpenVertex
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.SwappedPair

/-!
# A mirrored vertex with its inputs bent up

The family of a fusion vertex creates the pair on the root and lets a mirrored vertex receive the
legs. Bent up on the left it is a coupon with a word of cups created beside it, the root already
last, the lanes that read it so, the body of an open vertex with the sides seen from across, and
the caps of the legs as morphisms to the duals.

## Main definitions

* `LatticeConjectures.Skein.rootWord`: the word of a mirrored vertex seen from the root.
* `LatticeConjectures.Skein.headLanes`: lanes that read a sheeted object at the head of an edge.
* `LatticeConjectures.Skein.mirroredVertex`: cups, lanes and body with the root last.

## Main results

* `LatticeConjectures.Skein.createPair_mirrorVertex`: the family of a mirrored vertex is its body
  followed by a morphism of sheeted words.
* `LatticeConjectures.Skein.evalTranspose_besideEval`: the caps of a leg read at its head.
* `LatticeConjectures.Skein.fusionBend_mirrorBody`: a bent body of a mirrored vertex.
* `LatticeConjectures.Skein.fusionBend_map_mirrorVertex`: the bent image of the family.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Nested cups may be read through morphisms on their left legs. -/
theorem nestCups_map {X X' X'' Y Y' Y'' : C}
    (cX : 𝟙_ C ⟶ X' ⊗ X) (cY : 𝟙_ C ⟶ Y' ⊗ Y) (p : X' ⟶ X'') (q : Y' ⟶ Y'') :
    nestCups (cY ≫ q ▷ Y) (cX ≫ p ▷ X) = nestCups cY cX ≫ (q ⊗ₘ p) ▷ (X ⊗ Y) := by
  simp only [nestCups, Category.assoc]
  rw [← whisker_exchange_assoc]
  refine congrArg (cY ≫ ·) ?_
  rw [tensorHom_def']
  calc
    _ = Y' ◁ ((λ_ Y).inv ≫ cX ▷ Y ≫ (α_ X' X Y).hom ≫ p ▷ (X ⊗ Y)) ≫
        q ▷ (X'' ⊗ (X ⊗ Y)) ≫ (α_ Y'' X'' _).inv := by monoidal
    _ = _ := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      monoidal

variable [BraidedCategory C]

/-- The lanes that read a sheeted object beside an object at the head of an edge: the object first,
then the sheets, the top one first. -/
def headLanes (q : C × C) (a : C) : (tensor C).obj q ⊗ a ⟶ a ⊗ (q.2 ⊗ q.1) :=
  (half q a).hom ≫ a ◁ (β_ q.2 q.1).inv

/-- A word with the root last created beside a coupon, its lanes and the body of a vertex on the
middle. -/
def mirroredVertex {Z K₀ A K₁ B K₂ : C × C}
    (n : 𝟙_ (C × C) ⟶ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ Z)
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a b c : C} (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c) :
    𝟙_ C ⟶ ((tensor C).obj A ⊗ a) ⊗ (((tensor C).obj B ⊗ b) ⊗ ((tensor C).obj Z ⊗ c)) :=
  k ≫ create n _ ≫ passFirst _ Z (a ⊗ b) c ≫ vertexBody κ₀ A κ₁ B κ₂ a b ▷ _ ≫ (α_ _ _ _).hom

/-- The word of a mirrored vertex seen from the root, a word in the root and the other sides. -/
def rootWord {Z R q : C × C} (cR : 𝟙_ (C × C) ⟶ Z ⊗ R) (m : R ⊗ q ⟶ 𝟙_ (C × C)) : q ⟶ Z :=
  (λ_ q).inv ≫ cR ▷ q ≫ (α_ Z R q).hom ≫ Z ◁ m ≫ (ρ_ Z).hom

/-- **The family of a mirrored vertex**: its body, then the word seen from the root. -/
theorem createPair_mirrorVertex {Z R K₀ A K₁ B K₂ : C × C} (cR : 𝟙_ (C × C) ⟶ Z ⊗ R)
    (m : R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⟶ 𝟙_ (C × C))
    (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁)
    (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) {a b c : C} (k : a ⊗ b ⟶ c) :
    ((λ_ _).inv ≫ mapCup (tensor C) cR ▷ _ ≫ (α_ _ _ _).hom ≫
        (tensor C).obj Z ◁ mirrorVertex m γ₀ γ₁ γ₂ a b) ≫ (tensor C).obj Z ◁ k =
      mirrorBody γ₀ A γ₁ B γ₂ a b ≫ ((tensor C).map (rootWord cR m) ⊗ₘ k) := by
  have hρ : (tensor C).map (rootWord cR m) =
      (λ_ _).inv ≫ mapCup (tensor C) cR ▷ _ ≫ (α_ _ _ _).hom ≫
        (tensor C).obj Z ◁ (μ (tensor C) R _ ≫ (tensor C).map m ≫ η (tensor C)) ≫ (ρ_ _).hom := by
    simp only [rootWord, mapCup, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_rightUnitor,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
  rw [tensorHom_def, hρ, mirrorVertex]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  simp only [merge, annihilate, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  monoidal

/-- The cup of a word beside an object, with morphisms on its right legs, is the word created
beside the cup of the object. -/
theorem besideCup_comp {Q' Q Z : C × C} (c₀ : 𝟙_ (C × C) ⟶ Q' ⊗ Q) (ρ : Q ⟶ Z) {M' M c : C}
    (cM : 𝟙_ C ⟶ M' ⊗ M) (k : M ⟶ c) :
    besideCup c₀ cM ≫ _ ◁ ((tensor C).map ρ ⊗ₘ k) =
      (cM ≫ M' ◁ k) ≫ create (c₀ ≫ Q' ◁ ρ) (M' ⊗ c) ≫ passFirst Q' Z M' c := by
  have hs : mapCup (tensor C) c₀ ≫ (tensor C).obj Q' ◁ (tensor C).map ρ =
      mapCup (tensor C) (c₀ ≫ Q' ◁ ρ) := by
    simp only [mapCup, Category.assoc, Functor.map_comp, δ_natural_right]
  have hH : ∀ n : 𝟙_ (C × C) ⟶ Q' ⊗ Z,
      M' ◁ mapCup (tensor C) n ≫ (α_ _ _ _).inv ≫ (half Q' M').inv ▷ _ ≫ (α_ _ _ _).hom =
        (ρ_ M').hom ≫ create n M' ≫ split Q' Z M' ≫
          (tensor C).obj Q' ◁ (half Z M').hom := by
    intro n
    have hu : (half (𝟙_ (C × C)) M').hom =
        η (tensor C) ▷ M' ≫ (λ_ M').hom ≫ (ρ_ M').inv ≫ M' ◁ ε (tensor C) := by
      rw [← half_tensorUnit, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
        Category.id_comp]
    have hd : δ (tensor C) Q' Z ▷ M' ≫ (α_ _ _ _).hom ≫ (tensor C).obj Q' ◁ (half Z M').hom ≫
        (α_ _ _ _).inv ≫ (half Q' M').hom ▷ (tensor C).obj Z ≫ (α_ _ _ _).hom =
          (half (Q' ⊗ Z) M').hom ≫ M' ◁ δ (tensor C) Q' Z := by
      rw [← cancel_mono (M' ◁ μ (tensor C) Q' Z)]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [← half_μ, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
        Category.id_comp]
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (half Q' M').hom ▷ (tensor C).obj Z ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, split,
      Iso.inv_hom_id, Category.comp_id]
    rw [hd, create]
    simp only [comp_whiskerRight, Category.assoc]
    rw [half_naturality_left_assoc, hu]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp,
      mapCup]
    simp [← MonoidalCategory.whiskerLeft_comp]
  have hk : ((λ_ M).inv ≫ mapCup (tensor C) c₀ ▷ M ≫ (α_ _ _ M).hom) ≫
      (tensor C).obj Q' ◁ ((tensor C).map ρ ⊗ₘ k) =
        k ≫ (λ_ c).inv ≫ mapCup (tensor C) (c₀ ≫ Q' ◁ ρ) ▷ c ≫ (α_ _ _ c).hom := by
    rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, ← associator_naturality_middle,
      ← comp_whiskerRight_assoc, hs]
  rw [besideCup, nestCups]
  simp only [Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hk, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  refine congrArg (fun x => cM ≫ M' ◁ k ≫ x) ?_
  calc
    _ = 𝟙 _ ⊗≫ (M' ◁ mapCup (tensor C) (c₀ ≫ Q' ◁ ρ) ≫ (α_ _ _ _).inv ≫
        (half Q' M').inv ▷ _ ≫ (α_ _ _ _).hom) ▷ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [hH]
      simp only [create, split, passFirst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      monoidal

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Bending two inputs up on the left is sliding the morphism onto the nested cups of the other
side. -/
theorem fusionBend_eq_nestCups {X₁ X₂ W : C} (f : X₁ ⊗ X₂ ⟶ W) :
    fusionBend θ f = nestCups (leftCup θ X₂) (leftCup θ X₁) ≫ _ ◁ f ≫ (α_ _ _ _).hom := by
  rw [fusionBend, nestCups]
  monoidal

/-- The caps of a sheeted object beside an object are plain nested caps at the head of an edge. -/
theorem evalTranspose_besideEval {q' q : C × C} (e : q' ⊗ q ⟶ 𝟙_ (C × C)) {a' a : C}
    (ea : a' ⊗ a ⟶ 𝟙_ C) :
    evalTranspose (besideEval e ea) =
      headLanes q' a' ≫ evalTranspose (nestEval (nestEval e.1 e.2) ea) := by
  have he : mapCap (tensor C) e = (β_ q'.2 q'.1).inv ▷ _ ≫ nestEval e.1 e.2 :=
    tensorμ_comp_caps e.1 e.2
  rw [← evalTranspose_whiskerRight, headLanes, besideEval, he]
  refine congrArg evalTranspose ?_
  simp only [nestEval, tensor_obj]
  monoidal

omit [BraidedCategory C] in
/-- Nested caps at the head of an edge are the caps read in the window. -/
theorem evalTranspose_windowIso {I Zb Zt c Zb' Zt' c' : C} (i : I ≅ (Zb ⊗ Zt) ⊗ c)
    (eb : Zb' ⊗ Zb ⟶ 𝟙_ C) (et : Zt' ⊗ Zt ⟶ 𝟙_ C) (ec : c' ⊗ c ⟶ 𝟙_ C) :
    evalTranspose (nestEval (nestEval eb et) ec) ≫ i.homᘁ =
      (evalTranspose ec ⊗ₘ (evalTranspose et ⊗ₘ evalTranspose eb)) ≫ (windowIso i).hom := by
  have hn : ∀ {X X' X'' Y Y' Y'' : C} (p : X'' ⟶ X') (q : Y'' ⟶ Y') (f : X' ⊗ X ⟶ 𝟙_ C)
      (g : Y' ⊗ Y ⟶ 𝟙_ C),
      nestEval (p ▷ X ≫ f) (q ▷ Y ≫ g) = (q ⊗ₘ p) ▷ (X ⊗ Y) ≫ nestEval f g := fun p q f g => by
    simp only [nestEval, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
    rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal
  have hi : (windowIso i).hom =
      evalTranspose (_ ◁ i.hom ≫ ε_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ))) := by
    simp only [windowIso, rightDualIso, rightAdjointMate, evalTranspose, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  conv_lhs =>
    rw [← evalTranspose_evaluation eb, ← evalTranspose_evaluation et,
      ← evalTranspose_evaluation ec, hn, hn, evalTranspose_whiskerRight, Category.assoc]
  rw [hi, evalTranspose_comp_right, ExactPairing.tensor_evaluation]
  refine congrArg (fun f => _ ≫ evalTranspose f ≫ i.homᘁ) ?_
  simp only [nestEval, ExactPairing.tensor_evaluation]
  monoidal

/-- **A bent body of a mirrored vertex.** -/
theorem fusionBend_mirrorBody (hθ : TensorCat.IsTwist θ)
    {Z K₀ A K₁ B K₂ K₀' A' K₁' B' K₂' : C × C}
    {e₀ : K₀' ⊗ K₀ ⟶ 𝟙_ (C × C)} {c₀ : 𝟙_ (C × C) ⟶ K₀' ⊗ K₀}
    {eA : A' ⊗ A ⟶ 𝟙_ (C × C)} {cA : 𝟙_ (C × C) ⟶ A' ⊗ A}
    {e₁ : K₁' ⊗ K₁ ⟶ 𝟙_ (C × C)} {c₁ : 𝟙_ (C × C) ⟶ K₁' ⊗ K₁}
    {eB : B' ⊗ B ⟶ 𝟙_ (C × C)} {cB : 𝟙_ (C × C) ⟶ B' ⊗ B}
    {e₂ : K₂' ⊗ K₂ ⟶ 𝟙_ (C × C)} {c₂ : 𝟙_ (C × C) ⟶ K₂' ⊗ K₂}
    (h₀ : IsSwappedPair θ e₀.1 c₀.1 ∧ IsSwappedPair θ e₀.2 c₀.2)
    (hA : IsSwappedPair θ eA.1 cA.1 ∧ IsSwappedPair θ eA.2 cA.2)
    (h₁ : IsSwappedPair θ e₁.1 c₁.1 ∧ IsSwappedPair θ e₁.2 c₁.2)
    (hB : IsSwappedPair θ eB.1 cB.1 ∧ IsSwappedPair θ eB.2 cB.2)
    (h₂ : IsSwappedPair θ e₂.1 c₂.1 ∧ IsSwappedPair θ e₂.2 c₂.2)
    {a' a b' b c : C} {ea : a' ⊗ a ⟶ 𝟙_ C} {ca : 𝟙_ C ⟶ a' ⊗ a} {eb : b' ⊗ b ⟶ 𝟙_ C}
    {cb : 𝟙_ C ⟶ b' ⊗ b} (ha : IsSwappedPair θ ea ca) (hb : IsSwappedPair θ eb cb)
    (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁)
    (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) (ρ : K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))) ⟶ Z) (k : a ⊗ b ⟶ c) :
    fusionBend θ (mirrorBody γ₀ A γ₁ B γ₂ a b ≫ ((tensor C).map ρ ⊗ₘ k)) =
      mirroredVertex
          ((nestCups (nestCups (nestCups (nestCups c₂ cB) c₁) cA) c₀ ≫ _ ◁ ρ) ≫
            ((α_ ((K₂' ⊗ B') ⊗ K₁') A' K₀').hom ≫ (α_ (K₂' ⊗ B') K₁' _).hom ≫
              (α_ K₂' B' _).hom) ▷ Z)
          (cornerCap e₂ γ₂) (cornerCap e₁ γ₁) (cornerCap e₀ γ₀)
          (nestCups cb ca ≫ (b' ⊗ a') ◁ k) ≫
        (evalTranspose (besideEval eB eb) ⊗ₘ (evalTranspose (besideEval eA ea) ⊗ₘ 𝟙 _)) := by
  have pA := IsSwappedPair.beside hθ hA.1 hA.2 ha
  have pB := IsSwappedPair.beside hθ hB.1 hB.2 hb
  have pM := IsSwappedPair.beside hθ
    (h₀.1.nest hθ (hA.1.nest hθ (h₁.1.nest hθ (hB.1.nest hθ h₂.1))))
    (h₀.2.nest hθ (hA.2.nest hθ (h₁.2.nest hθ (hB.2.nest hθ h₂.2)))) (ha.nest hθ hb)
    (e := nestEval e₀ (nestEval eA (nestEval e₁ (nestEval eB e₂))))
    (c := nestCups (nestCups (nestCups (nestCups c₂ cB) c₁) cA) c₀)
  rw [fusionBend_eq_nestCups, ← pA.cup_evalTranspose, ← pB.cup_evalTranspose, nestCups_map,
    Category.assoc,
    ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% (pA.nest hθ pB).cup_comp pM (isMate_mirrorBody e₀ eA e₁ eB e₂ ea eb γ₀ γ₁ γ₂),
    ← whisker_exchange_assoc, reassoc_of% besideCup_comp, mirroredVertex]
  generalize (α_ ((K₂' ⊗ B') ⊗ K₁') A' K₀').hom ≫ (α_ (K₂' ⊗ B') K₁' _).hom ≫
    (α_ K₂' B' _).hom = g
  have hg : ∀ (M c : C), (tensor C).map (g ▷ Z) ▷ (M ⊗ c) ≫ passFirst _ Z M c =
      passFirst _ Z M c ≫ (tensor C).map g ▷ M ▷ _ := fun M c => by
    rw [passFirst, ← tensorHom_id g Z, split_map_assoc, (tensor C).map_id, id_whiskerRight,
      tensorHom_id, ← whisker_exchange_assoc, associator_inv_naturality_left, passFirst]
    simp only [Category.assoc]
  simp only [create_map, (tensor C).map_comp, comp_whiskerRight, Category.assoc, reassoc_of% hg]
  rw [← MonoidalCategory.tensorHom_id (evalTranspose _ ⊗ₘ evalTranspose _), associator_naturality]

section Map

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (F : D ⥤ C)
  [F.Braided]

omit [RightRigidCategory C] in
/-- A sheeted object beside an object is natural in the sheets. -/
theorem besideIso_naturality_left {p q : D × D} (g : p ⟶ q) (a : D) :
    (tensor C).map ((F.prod F).map g) ▷ F.obj a ≫ (besideIso F q a).hom =
      (besideIso F p a).hom ≫ F.map ((tensor D).map g ▷ a) := by
  simp only [besideIso, Iso.trans_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom,
    Category.assoc]
  dsimp only [tensor_obj, tensor_map, Functor.prod_obj, Functor.prod_map]
  rw [← μ_natural_left, ← comp_whiskerRight_assoc, μ_natural, comp_whiskerRight_assoc]

/-- **The bent image of the family of a mirrored vertex.** -/
theorem fusionBend_map_mirrorVertex (hθ : TensorCat.IsTwist θ) {Z R K₀ A K₁ B K₂ : D × D}
    (cR : 𝟙_ (D × D) ⟶ Z ⊗ R) (m : R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⟶ 𝟙_ (D × D))
    (γ₀ : 𝟙_ D ⟶ (tensor D).obj K₀) (γ₁ : 𝟙_ D ⟶ (tensor D).obj K₁)
    (γ₂ : 𝟙_ D ⟶ (tensor D).obj K₂) {a b c : D} (k : a ⊗ b ⟶ c) {K₀' A' K₁' B' K₂' : C × C}
    {e₀ : K₀' ⊗ (F.prod F).obj K₀ ⟶ 𝟙_ (C × C)} {c₀ : 𝟙_ (C × C) ⟶ K₀' ⊗ (F.prod F).obj K₀}
    {eA : A' ⊗ (F.prod F).obj A ⟶ 𝟙_ (C × C)} {cA : 𝟙_ (C × C) ⟶ A' ⊗ (F.prod F).obj A}
    {e₁ : K₁' ⊗ (F.prod F).obj K₁ ⟶ 𝟙_ (C × C)} {c₁ : 𝟙_ (C × C) ⟶ K₁' ⊗ (F.prod F).obj K₁}
    {eB : B' ⊗ (F.prod F).obj B ⟶ 𝟙_ (C × C)} {cB : 𝟙_ (C × C) ⟶ B' ⊗ (F.prod F).obj B}
    {e₂ : K₂' ⊗ (F.prod F).obj K₂ ⟶ 𝟙_ (C × C)} {c₂ : 𝟙_ (C × C) ⟶ K₂' ⊗ (F.prod F).obj K₂}
    (h₀ : IsSwappedPair θ e₀.1 c₀.1 ∧ IsSwappedPair θ e₀.2 c₀.2)
    (hA : IsSwappedPair θ eA.1 cA.1 ∧ IsSwappedPair θ eA.2 cA.2)
    (h₁ : IsSwappedPair θ e₁.1 c₁.1 ∧ IsSwappedPair θ e₁.2 c₁.2)
    (hB : IsSwappedPair θ eB.1 cB.1 ∧ IsSwappedPair θ eB.2 cB.2)
    (h₂ : IsSwappedPair θ e₂.1 c₂.1 ∧ IsSwappedPair θ e₂.2 c₂.2)
    {a' b' : C} {ea : a' ⊗ F.obj a ⟶ 𝟙_ C} {ca : 𝟙_ C ⟶ a' ⊗ F.obj a}
    {eb : b' ⊗ F.obj b ⟶ 𝟙_ C} {cb : 𝟙_ C ⟶ b' ⊗ F.obj b} (ha : IsSwappedPair θ ea ca)
    (hb : IsSwappedPair θ eb cb) :
    fusionBend θ (μ F _ _ ≫ F.map (((λ_ _).inv ≫ mapCup (tensor D) cR ▷ _ ≫ (α_ _ _ _).hom ≫
        (tensor D).obj Z ◁ mirrorVertex m γ₀ γ₁ γ₂ a b) ≫ (tensor D).obj Z ◁ k)) =
      mirroredVertex
          ((nestCups (nestCups (nestCups (nestCups c₂ cB) c₁) cA) c₀ ≫
              _ ◁ ((vertexTailIso F K₀ A K₁ B K₂).hom ≫ (F.prod F).map (rootWord cR m))) ≫
            ((α_ ((K₂' ⊗ B') ⊗ K₁') A' K₀').hom ≫ (α_ (K₂' ⊗ B') K₁' _).hom ≫
              (α_ K₂' B' _).hom) ▷ _)
          (cornerCap e₂ (cupImage F γ₂)) (cornerCap e₁ (cupImage F γ₁))
          (cornerCap e₀ (cupImage F γ₀)) (nestCups cb ca ≫ (b' ⊗ a') ◁ (μ F a b ≫ F.map k)) ≫
        ((evalTranspose (besideEval eB eb) ≫ ((besideIso F B b).inv)ᘁ) ⊗ₘ
          ((evalTranspose (besideEval eA ea) ≫ ((besideIso F A a).inv)ᘁ) ⊗ₘ
            (besideIso F Z c).hom)) := by
  have h : μ F _ _ ≫ F.map (mirrorBody γ₀ A γ₁ B γ₂ a b ≫ ((tensor D).map (rootWord cR m) ⊗ₘ k)) =
      ((besideIso F A a).inv ⊗ₘ (besideIso F B b).inv) ≫
        (mirrorBody (cupImage F γ₀) ((F.prod F).obj A) (cupImage F γ₁) ((F.prod F).obj B)
            (cupImage F γ₂) (F.obj a) (F.obj b) ≫
          ((tensor C).map ((vertexTailIso F K₀ A K₁ B K₂).hom ≫ (F.prod F).map (rootWord cR m)) ⊗ₘ
            (μ F a b ≫ F.map k))) ≫ (besideIso F Z c).hom := by
    rw [← cancel_epi (besideIso F A a ⊗ᵢ besideIso F B b).hom]
    simp only [tensorIso_hom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp, F.map_comp, Category.assoc, tensorHom_def (C := D), map_mirrorBody_assoc,
      Functor.map_comp (tensor C)]
    rw [← reassoc_of% besideIso_naturality_left F, ← besideIso_naturality, tensorHom_def]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]
  rw [createPair_mirrorVertex, h, fusionBend_comp, fusionBend_mirrorBody hθ h₀ hA h₁ hB h₂ ha hb,
    Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

end Map

end LatticeConjectures.Skein
