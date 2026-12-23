/-
A bent open vertex as turned cups, lanes and caps.
-/
import Canon.Lemmas.LatticeConjectures.Modular.RingBend
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Bend
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.OpenVertex
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Turn

/-!
# An open vertex with its input bent up

The family of an open vertex, its input bent up on the right, is the created word turned to have
the root last, the lanes that read it so, the caps on the corners and the transposes of the caps
of the bundle on the root, read in the dual of the input through the dual of a tensor product.

## Main definitions

* `LatticeConjectures.Skein.windowIso`: the window of a root as the dual of its input.

## Main results

* `LatticeConjectures.Skein.splitBend_openVertex`: a bent open vertex.
* `LatticeConjectures.Skein.map_capBend_openVertex`: the family of an open vertex under a functor.
* `LatticeConjectures.Skein.splitBend_map_openVertex`: its image, bent.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The cup of a chosen dual read in another dual of the object. -/
theorem coevaluation_rightDualIso {A Y : C} [HasRightDual A] (p : ExactPairing A Y) :
    @ExactPairing.coevaluation C _ _ A Y p ≫
        A ◁ (rightDualIso p HasRightDual.exact).hom = η_ A Aᘁ := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ A A ⟨Aᘁ⟩ ⟨Y⟩ (𝟙 A)
  simp only [id_whiskerRight, Category.comp_id] at h
  exact h

variable [BraidedCategory C]

/-- A word created beside two objects. -/
theorem create_whiskerRight {q : C × C} (n : 𝟙_ (C × C) ⟶ q) (X Y : C) :
    create n X ▷ Y ≫ (α_ _ X Y).hom = create n (X ⊗ Y) := by
  simp only [create, comp_whiskerRight, Category.assoc]
  monoidal

/-- Reading off a first factor beside two objects. -/
theorem split_whiskerRight (p q : C × C) (X Y : C) :
    split p q X ▷ Y ≫ (α_ _ _ Y).hom ≫ (tensor C).obj p ◁ (α_ _ X Y).hom =
      (α_ _ X Y).hom ≫ split p q (X ⊗ Y) := by
  simp only [split, comp_whiskerRight, Category.assoc]
  monoidal

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The window of a root, the dual of the edge and of its bundle in two sheets, as the dual of
the input. -/
def windowIso {A Zb Zt c : C} (i : A ≅ (Zb ⊗ Zt) ⊗ c) : cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ) ≅ Aᘁ :=
  rightDualIso (exactPairingCongrLeft (Y := cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) i) HasRightDual.exact

omit [BraidedCategory C] in
/-- The chosen cup of the input is the nested cups read in the window. -/
theorem coevaluation_windowIso {A Zb Zt c : C} (i : A ≅ (Zb ⊗ Zt) ⊗ c) :
    η_ A Aᘁ =
      η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) ≫ i.inv ▷ _ ≫ A ◁ (windowIso i).hom := by
  rw [← coevaluation_rightDualIso (exactPairingCongrLeft (Y := cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) i)]
  exact Category.assoc _ _ _

omit [BraidedCategory C] in
/-- An input bent up through an isomorphism. -/
theorem splitBend_iso_comp {A Zb Zt c W₁ W₂ : C} (i : A ≅ (Zb ⊗ Zt) ⊗ c)
    (g : (Zb ⊗ Zt) ⊗ c ⟶ W₁ ⊗ W₂) :
    splitBend (i.hom ≫ g) =
      (η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) ≫ g ▷ _ ≫ (α_ _ _ _).hom) ≫
        W₁ ◁ W₂ ◁ (windowIso i).hom := by
  rw [splitBend, coevaluation_windowIso i]
  simp only [Category.assoc, ← associator_naturality_right]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- **A bent open vertex.** The word turned to have the root last, its lanes, and the body on
the middle. -/
theorem splitBend_openVertex (hθ : TensorCat.IsRibbon θ) {A c a b Zb Zt : C} {R q : C × C}
    {W₁ W₂ : C} (i : A ≅ (Zb ⊗ Zt) ⊗ c) (eb : Zb ⊗ R.1 ⟶ 𝟙_ C) (et : Zt ⊗ R.2 ⟶ 𝟙_ C)
    (n : 𝟙_ (C × C) ⟶ R ⊗ q) (k : c ⟶ a ⊗ b)
    (L : (tensor C).obj q ⊗ (a ⊗ b) ⟶ W₁ ⊗ W₂) :
    splitBend (i.hom ≫ (Zb ⊗ Zt) ◁ (k ≫ create n (a ⊗ b) ≫ split R q (a ⊗ b) ≫
        (tensor C).obj R ◁ L) ≫ (α_ _ _ _).inv ≫
          (μ (tensor C) (Zb, Zt) R ≫ (eb ⊗ₘ et) ≫ (λ_ _).hom) ▷ _ ≫ (λ_ _).hom) =
      (η_ c cᘁ ≫ k ▷ cᘁ) ≫ create (n ≫ rootRotate (θ := θ) R q) ((a ⊗ b) ⊗ cᘁ) ≫
        rootLanes q R ((a ⊗ b) ⊗ cᘁ) ≫
          (((α_ _ (a ⊗ b) cᘁ).inv ≫ L ▷ cᘁ) ⊗ₘ (capTranspose θ et ⊗ₘ capTranspose θ eb)) ≫
            (α_ _ cᘁ _).hom ≫ (α_ W₁ W₂ _).hom ≫ W₁ ◁ W₂ ◁ (windowIso i).hom := by
  rw [splitBend_iso_comp i]
  have hv : (η_ c cᘁ ≫ (k ≫ create n (a ⊗ b) ≫ split R q (a ⊗ b) ≫
      (tensor C).obj R ◁ L) ▷ cᘁ) ≫ (α_ _ _ _).hom =
      (η_ c cᘁ ≫ k ▷ cᘁ) ≫ create n ((a ⊗ b) ⊗ cᘁ) ≫ split R q _ ≫
        (tensor C).obj R ◁ ((α_ _ (a ⊗ b) cᘁ).inv ≫ L ▷ cᘁ) := by
    simp only [comp_whiskerRight, Category.assoc, ← create_whiskerRight]
    rw [← reassoc_of% split_whiskerRight R q (a ⊗ b) cᘁ, associator_naturality_middle,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
  have h := bend_capBend_create hθ (Z := (Zb, Zt)) eb et n (η_ c cᘁ ≫ k ▷ cᘁ)
    ((α_ _ (a ⊗ b) cᘁ).inv ≫ L ▷ cᘁ)
  rw [← hv] at h
  simp only [Category.assoc] at h ⊢
  rw [← reassoc_of% h]
  generalize μ (tensor C) (Zb, Zt) R ≫ (eb ⊗ₘ et) ≫ (λ_ _).hom = e
  generalize k ≫ create n (a ⊗ b) ≫ split R q (a ⊗ b) ≫ (tensor C).obj R ◁ L = g
  generalize (windowIso i).hom = w
  dsimp only [tensor_obj] at *
  rw [show η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) = nestedCup Zb Zt ≫
      ((ρ_ (Zb ⊗ Zt)).inv ≫ (Zb ⊗ Zt) ◁ η_ c cᘁ) ▷ (Ztᘁ ⊗ Zbᘁ) ⊗≫ 𝟙 _ by
    simp only [ExactPairing.coevaluation, ExactPairing.coevaluation', nestedCup, nestCups]
    monoidal]
  simp only [capBend]
  monoidal

section Map

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (F : D ⥤ C)
  [F.Braided]

/-- The input of a vertex whose bundle is in two sheets, factor by factor. -/
abbrev inputIso (Z : D × D) (c : D) :
    F.obj ((tensor D).obj Z ⊗ c) ≅ (F.obj Z.1 ⊗ F.obj Z.2) ⊗ F.obj c :=
  (Functor.Monoidal.μIso F _ c).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso F Z.1 Z.2).symm _

omit [RightRigidCategory C] in
/-- The bundle cap of two sheets under a functor. -/
theorem map_bundleCap {Z R : D × D} (eb : Z.1 ⊗ R.1 ⟶ 𝟙_ D) (et : Z.2 ⊗ R.2 ⟶ 𝟙_ D) :
    (μ F Z.1 Z.2 ⊗ₘ μ F R.1 R.2) ≫ μ F _ _ ≫
        F.map (μ (tensor D) Z R ≫ (tensor D).map (Y := 𝟙_ (D × D)) (eb, et) ≫ η (tensor D)) ≫
          η F =
      μ (tensor C) (F.obj Z.1, F.obj Z.2) (F.obj R.1, F.obj R.2) ≫
        (mapCap F eb ⊗ₘ mapCap F et) ≫ (λ_ _).hom := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ F Z.1 Z.2 R.1 R.2
  simp only [tensor_μ, tensor_η, tensor_map, tensor_obj, F.map_comp, Category.assoc]
  dsimp only [tensor_obj, prodMonoidal_tensorObj, prodMonoidal_tensorUnit] at h ⊢
  rw [← reassoc_of% h, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← leftUnitor_naturality, ← tensorHom_def_assoc]
  simp only [mapCap, tensorHom_comp_tensorHom_assoc, Category.assoc]

omit [RightRigidCategory C] in
/-- **The family of an open vertex under a braided functor.** -/
theorem map_capBend_openVertex {Z R K₀ A K₁ B K₂ : D × D} {a b c : D}
    (eb : Z.1 ⊗ R.1 ⟶ 𝟙_ D) (et : Z.2 ⊗ R.2 ⟶ 𝟙_ D)
    (n : 𝟙_ (D × D) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor D).obj K₀ ⟶ 𝟙_ D) (κ₁ : (tensor D).obj K₁ ⟶ 𝟙_ D)
    (κ₂ : (tensor D).obj K₂ ⟶ 𝟙_ D) (k : c ⟶ a ⊗ b) :
    F.map ((tensor D).obj Z ◁ k ≫ (tensor D).obj Z ◁ openVertex n κ₀ κ₁ κ₂ a b ≫
        (α_ _ _ _).inv ≫
          (μ (tensor D) Z R ≫ (tensor D).map (Y := 𝟙_ (D × D)) (eb, et) ≫ η (tensor D)) ▷ _ ≫
            (λ_ _).hom) ≫
        δ F _ _ =
      (inputIso F Z c).hom ≫
        ((F.obj Z.1 ⊗ F.obj Z.2) ◁ ((F.map k ≫ δ F a b) ≫ openVertex (vertexWordImage F n)
            (capImage F κ₀) (capImage F κ₁) (capImage F κ₂) (F.obj a) (F.obj b)) ≫
          (α_ _ _ _).inv ≫
            (μ (tensor C) (F.obj Z.1, F.obj Z.2) (F.obj R.1, F.obj R.2) ≫
              (mapCap F eb ⊗ₘ mapCap F et) ≫ (λ_ _).hom) ▷ _ ≫ (λ_ _).hom) ≫
          ((besideIso F A a).hom ⊗ₘ (besideIso F B b).hom) := by
  rw [← map_bundleCap F eb et]
  generalize μ (tensor D) Z R ≫ (tensor D).map (Y := 𝟙_ (D × D)) (eb, et) ≫ η (tensor D) = e
  have h := map_openVertex F n κ₀ κ₁ κ₂ a b
  generalize openVertex n κ₀ κ₁ κ₂ a b = g at h ⊢
  generalize openVertex (vertexWordImage F n) (capImage F κ₀) (capImage F κ₁) (capImage F κ₂)
    (F.obj a) (F.obj b) = g' at h ⊢
  have h' : F.map g = δ F a b ≫ g' ≫ (tensor C).obj ((F.prod F).obj R) ◁
      (((besideIso F A a).hom ⊗ₘ (besideIso F B b).hom) ≫ μ F _ _) ≫ (besideIso F R _).hom := by
    rw [← h, Functor.Monoidal.δ_μ_assoc]
  have h₁ : ∀ {X W c : D} (e : (tensor D).obj Z ⊗ X ⟶ 𝟙_ D) (f : c ⟶ X ⊗ W),
      F.map ((tensor D).obj Z ◁ f ≫ (α_ _ _ _).inv ≫ e ▷ W ≫ (λ_ W).hom) =
        δ F _ c ≫ F.obj ((tensor D).obj Z) ◁ (F.map f ≫ δ F X W) ≫ (α_ _ _ _).inv ≫
          (μ F _ X ≫ F.map e ≫ η F) ▷ F.obj W ≫ (λ_ _).hom := fun e f => by
    simp
  rw [← whiskerLeft_comp_assoc, h₁, F.map_comp, h']
  simp only [inputIso, besideIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  generalize (μ F A.1 A.2 ▷ F.obj a ≫ μ F _ _) ⊗ₘ (μ F B.1 B.2 ▷ F.obj b ≫ μ F _ _) = w
  dsimp only [tensor_obj, Functor.prod_obj]
  generalize F.map e = e'
  simp only [Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (F.obj (Z.1 ⊗ Z.2))]
  simp only [Category.assoc]
  rw [← whisker_exchange, ← whiskerLeft_comp_assoc (F.obj R.1 ⊗ F.obj R.2), Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← leftUnitor_naturality w,
    ← whisker_exchange_assoc (δ F Z.1 Z.2), associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc (δ F Z.1 Z.2), Functor.Monoidal.δ_μ, id_whiskerRight,
    Category.id_comp, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, comp_whiskerRight (F.obj (Z.1 ⊗ Z.2) ◁ μ F R.1 R.2)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc]

/-- **The image of the family of an open vertex, its input bent up.** -/
theorem splitBend_map_openVertex (hθ : TensorCat.IsRibbon θ) {Z R K₀ A K₁ B K₂ : D × D}
    {a b c : D} (eb : Z.1 ⊗ R.1 ⟶ 𝟙_ D) (et : Z.2 ⊗ R.2 ⟶ 𝟙_ D)
    (n : 𝟙_ (D × D) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor D).obj K₀ ⟶ 𝟙_ D) (κ₁ : (tensor D).obj K₁ ⟶ 𝟙_ D)
    (κ₂ : (tensor D).obj K₂ ⟶ 𝟙_ D) (k : c ⟶ a ⊗ b) :
    let K := fun p => (F.prod F).obj p
    let q := K K₀ ⊗ (K A ⊗ (K K₁ ⊗ (K B ⊗ K K₂)))
    let M := (F.obj a ⊗ F.obj b) ⊗ (F.obj c)ᘁ
    splitBend (F.map ((tensor D).obj Z ◁ k ≫ (tensor D).obj Z ◁ openVertex n κ₀ κ₁ κ₂ a b ≫
        (α_ _ _ _).inv ≫
          (μ (tensor D) Z R ≫ (tensor D).map (Y := 𝟙_ (D × D)) (eb, et) ≫ η (tensor D)) ▷ _ ≫
            (λ_ _).hom) ≫ δ F _ _) =
      (η_ (F.obj c) (F.obj c)ᘁ ≫ (F.map k ≫ δ F a b) ▷ (F.obj c)ᘁ) ≫
        create (vertexWordImage F n ≫ rootRotate (θ := θ) (K R) q) M ≫ rootLanes q (K R) M ≫
          (((α_ _ _ _).inv ≫ vertexBody (capImage F κ₀) (K A) (capImage F κ₁) (K B)
              (capImage F κ₂) (F.obj a) (F.obj b) ▷ (F.obj c)ᘁ) ⊗ₘ
            (capTranspose θ (mapCap F et) ⊗ₘ capTranspose θ (mapCap F eb))) ≫
            (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
              ((besideIso F A a).hom ⊗ₘ
                ((besideIso F B b).hom ⊗ₘ (windowIso (inputIso F Z c)).hom)) := by
  intro K q M
  have hc : ∀ {X P P' Q Q' : C} (f : X ⟶ P ⊗ Q) (p : P ⟶ P') (r : Q ⟶ Q'),
      splitBend (f ≫ (p ⊗ₘ r)) = splitBend f ≫ (p ⊗ₘ r ▷ Xᘁ) := fun f p r => by
    simpa [rightAdjointMate_id] using splitBend_comp (𝟙 _) f p r
  rw [map_capBend_openVertex F eb et n κ₀ κ₁ κ₂ k, ← Category.assoc (inputIso F Z c).hom, hc,
    openVertex]
  erw [splitBend_openVertex hθ (inputIso F Z c)]
  simp only [Category.assoc, ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rfl

end Map

end LatticeConjectures.Skein
