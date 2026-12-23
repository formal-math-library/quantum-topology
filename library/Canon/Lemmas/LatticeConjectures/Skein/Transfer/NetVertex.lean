/-
A bent open vertex of selected curves in the objects of signed points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.BentVertex
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps

/-!
# A bent vertex of a net in the objects of signed points

The realisation carries the open vertex of the selected curves at a root to cups, lanes and caps
in the objects of signed points. Bent up on the right, it is the old coupon with the turned cups
created beside it, the lanes, the caps on the corners and three end maps: on each leg the strings
beside the old label read as the leg, and on the root the transposed nested caps in the window.

## Main definitions

* `LatticeConjectures.Skein.turnedVertex`: an open vertex with its root turned to the last place.
* `LatticeConjectures.Skein.bundleRowIso`: strings beside a label, point by point.
* `LatticeConjectures.Skein.Splittings.Vacuum.legEnd`,
  `LatticeConjectures.Skein.Splittings.Vacuum.rootEnd`: the three end maps.

## Main results

* `LatticeConjectures.Skein.windowIso_naturality`: the window is natural in its three objects.
* `LatticeConjectures.Skein.Splittings.Vacuum.splitBend_openFamily`,
  `LatticeConjectures.Skein.Splittings.Vacuum.splitBend_netFamily`: a bent vertex of words, and of
  selected curves.
* `LatticeConjectures.Skein.Splittings.Vacuum.exists_isCups_netRowWord`: its word is cups.
-/

universe w v u t

open CategoryTheory MonoidalCategory BraidedCategory Limits Functor.LaxMonoidal
  Functor.OplaxMonoidal FusionTheory CombinatorialMapB

noncomputable section

namespace LatticeConjectures.Skein

open Modular

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into the dual side of a pairing is determined by the bent morphism. -/
theorem eq_of_coevaluation_comp {X Y Z : C} [ExactPairing X Y] {f g : Y ⟶ Z}
    (h : η_ X Y ≫ X ◁ f = η_ X Y ≫ X ◁ g) : f = g := by
  rw [← cancel_epi (ρ_ Y).hom]
  refine (tensorLeftHomEquiv (𝟙_ C) X Y Z).injective ?_
  simpa [tensorLeftHomEquiv, unitors_inv_equal] using h

/-- Bent morphisms of two pairings give a bent morphism of their product. -/
theorem coevaluation_tensor_map {X X' Y Y' Xd X'd Yd Y'd : C} [ExactPairing X Xd]
    [ExactPairing X' X'd] [ExactPairing Y Yd] [ExactPairing Y' Y'd] {f : X ⟶ X'} {p : X'd ⟶ Xd}
    {g : Y ⟶ Y'} {q : Y'd ⟶ Yd} (hf : η_ X' X'd ≫ X' ◁ p = η_ X Xd ≫ f ▷ Xd)
    (hg : η_ Y' Y'd ≫ Y' ◁ q = η_ Y Yd ≫ g ▷ Yd) :
    η_ (X' ⊗ Y') (Y'd ⊗ X'd) ≫ _ ◁ (q ⊗ₘ p) = η_ (X ⊗ Y) (Yd ⊗ Xd) ≫ (f ⊗ₘ g) ▷ _ := by
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ X' X'd ⊗≫ (X' ◁ η_ Y' Y'd) ▷ X'd ⊗≫ (X' ⊗ Y') ◁ (q ⊗ₘ p) := by monoidal
    _ = η_ X' X'd ⊗≫ X' ◁ ((η_ Y' Y'd ≫ Y' ◁ q) ▷ X'd ⊗≫ (Y' ⊗ Yd) ◁ p) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def q p]; monoidal
    _ = η_ X' X'd ⊗≫ X' ◁ ((η_ Y Yd ≫ g ▷ Yd) ▷ X'd ≫ (Y' ⊗ Yd) ◁ p) ⊗≫ 𝟙 _ := by
      rw [hg]; monoidal
    _ = η_ X' X'd ⊗≫ X' ◁ (𝟙_ C ◁ p ≫ (η_ Y Yd ≫ g ▷ Yd) ▷ Xd) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = (η_ X' X'd ≫ X' ◁ p) ⊗≫ X' ◁ (η_ Y Yd ≫ g ▷ Yd) ▷ Xd ⊗≫ 𝟙 _ := by monoidal
    _ = η_ X Xd ⊗≫ (f ▷ (𝟙_ C ⊗ Xd) ≫ X' ◁ (η_ Y Yd ≫ g ▷ Yd) ▷ Xd) ⊗≫ 𝟙 _ := by
      rw [hf]; monoidal
    _ = η_ X Xd ⊗≫ (X ◁ (η_ Y Yd ≫ g ▷ Yd) ▷ Xd ≫ f ▷ ((Y' ⊗ Yd) ⊗ Xd)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by rw [tensorHom_def']; monoidal

variable [RightRigidCategory C]

/-- The window is natural in the edge and the two sheets. -/
theorem windowIso_naturality {A Zb Zt c Zb' Zt' c' : C} (i : A ≅ (Zb ⊗ Zt) ⊗ c) (gb : Zb ≅ Zb')
    (gt : Zt ≅ Zt') (gc : c ≅ c') :
    (gc.homᘁ ⊗ₘ (gt.homᘁ ⊗ₘ gb.homᘁ)) ≫ (windowIso i).hom =
      (windowIso (i ≪≫ ((gb ⊗ᵢ gt) ⊗ᵢ gc))).hom := by
  let _ : ExactPairing A (c'ᘁ ⊗ (Zt'ᘁ ⊗ Zb'ᘁ)) := exactPairingCongrLeft (i ≪≫ ((gb ⊗ᵢ gt) ⊗ᵢ gc))
  refine eq_of_coevaluation_comp (X := A) ?_
  change (η_ _ _ ≫ _ ▷ _) ≫ _ = (η_ _ _ ≫ _ ▷ _) ≫ _
  have h := coevaluation_tensor_map
    (coevaluation_tensor_map (coevaluation_comp_rightAdjointMate gb.hom)
      (coevaluation_comp_rightAdjointMate gt.hom))
    (coevaluation_comp_rightAdjointMate gc.hom)
  rw [Category.assoc, Category.assoc, ← coevaluation_windowIso, MonoidalCategory.whiskerLeft_comp,
    ← whisker_exchange_assoc, reassoc_of% h, coevaluation_windowIso i]
  simp only [Iso.trans_inv, tensorIso_inv, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Transposing a cap is natural in both legs. -/
theorem capTranspose_naturality {Z Z' R R' : C} (gZ : Z ⟶ Z') (gR : R ⟶ R')
    (e : Z' ⊗ R' ⟶ 𝟙_ C) :
    capTranspose θ ((gZ ⊗ₘ gR) ≫ e) = gR ≫ capTranspose θ e ≫ gZᘁ := by
  rw [capTranspose, capTranspose, tensorHom_def, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, leftCup_naturality, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← associator_naturality_right_assoc]

omit [RightRigidCategory C] in
/-- Turning the root to the last place is natural. -/
theorem rootRotate_naturality {R R' q q' : C × C} (g : R ⟶ R') (h : q ⟶ q') :
    (g ⊗ₘ h) ≫ rootRotate (θ := θ) R' q' = rootRotate (θ := θ) R q ≫ (h ⊗ₘ g) := by
  refine Prod.ext ?_ ?_
  · simp only [rootRotate, prod_comp, prodMonoidal_tensorHom, Category.assoc]
    rw [braiding_inv_naturality_assoc, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fun x => _ ≫ _ ≫ _ ◁ x) (θ.inv.naturality g.1)
  · simp only [rootRotate, prod_comp, prodMonoidal_tensorHom, Category.assoc]
    rw [braiding_naturality_assoc, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fun x => _ ≫ _ ≫ _ ◁ x) (θ.hom.naturality g.2)

omit [RightRigidCategory C] in
/-- The lanes are natural in the word, the root and the middle. -/
@[reassoc]
theorem rootLanes_naturality {q q' R R' : C × C} {M M' : C} (h : q ⟶ q') (g : R ⟶ R')
    (f : M ⟶ M') :
    ((tensor C).map (h ⊗ₘ g) ⊗ₘ f) ≫ rootLanes q' R' M' =
      rootLanes q R M ≫ (((tensor C).map h ⊗ₘ f) ⊗ₘ (g.2 ⊗ₘ g.1)) := by
  have hb : (tensor C).map g ≫ (β_ R'.2 R'.1).inv = (β_ R.2 R.1).inv ≫ (g.2 ⊗ₘ g.1) :=
    braiding_inv_naturality g.1 g.2
  have hi : ((tensor C).map g ⊗ₘ f) ≫ (half R' M').hom ≫ M' ◁ (β_ R'.2 R'.1).inv =
      ((half R M).hom ≫ M ◁ (β_ R.2 R.1).inv) ≫ (f ⊗ₘ (g.2 ⊗ₘ g.1)) := by
    rw [tensorHom_def, Category.assoc, half_naturality_assoc, half_naturality_left_assoc,
      ← MonoidalCategory.id_tensorHom M, ← MonoidalCategory.id_tensorHom M,
      ← MonoidalCategory.tensorHom_id f, ← MonoidalCategory.id_tensorHom M',
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc,
      tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id, hb]
  rw [tensorHom_def, rootLanes, rootLanes, Category.assoc, split_naturality_assoc,
    split_map_assoc, Category.assoc, Category.assoc, ← associator_inv_naturality,
    ← MonoidalCategory.id_tensorHom ((tensor C).obj q'),
    ← MonoidalCategory.id_tensorHom ((tensor C).obj q),
    ← MonoidalCategory.id_tensorHom ((tensor C).obj q'), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  refine congrArg (fun x => _ ≫ x ≫ _) ?_
  rw [← hi, tensorHom_def ((tensor C).map g) f, Category.assoc, Category.id_comp,
    Category.comp_id]
  simp

omit [RightRigidCategory C] in
/-- The body of a vertex is natural in the sides and the two objects. -/
theorem vertexBody_map {K₀ A K₁ B K₂ K₀' A' K₁' B' K₂' : C × C} {a a' b b' : C} (g₀ : K₀ ⟶ K₀')
    (gA : A ⟶ A') (g₁ : K₁ ⟶ K₁') (gB : B ⟶ B') (g₂ : K₂ ⟶ K₂')
    (κ₀ : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂' ⟶ 𝟙_ C) (f : a ⟶ a') (g : b ⟶ b') :
    ((tensor C).map (g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))) ⊗ₘ (f ⊗ₘ g)) ≫
        vertexBody κ₀ A' κ₁ B' κ₂ a' b' =
      vertexBody ((tensor C).map g₀ ≫ κ₀) A ((tensor C).map g₁ ≫ κ₁) B
          ((tensor C).map g₂ ≫ κ₂) a b ≫
        (((tensor C).map gA ⊗ₘ f) ⊗ₘ ((tensor C).map gB ⊗ₘ g)) := by
  rw [tensorHom_def', Category.assoc, vertexBody, capFirst_map_assoc, passFirst_map_assoc,
    ← id_tensorHom (((tensor C).obj A') ⊗ a'), tensorHom_comp_tensorHom, Category.comp_id,
    capFirst_map_assoc, capLast_map, capFirst_naturality_assoc, passFirst_naturality_assoc,
    tensorHom_comp_tensorHom, capFirst_naturality_assoc, capLast_naturality_assoc, vertexBody]
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, ← MonoidalCategory.tensorHom_id]

/-- A created word turned to have the root last, its lanes and the body of the vertex on the
middle, beside a bent coupon. -/
def turnedVertex (θ : 𝟭 C ≅ 𝟭 C) {R K₀ A K₁ B K₂ : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a b c : C} (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c) :
    𝟙_ C ⟶ ((tensor C).obj A ⊗ a) ⊗ (((tensor C).obj B ⊗ b) ⊗ (c ⊗ (R.2 ⊗ R.1))) :=
  k ≫ create (n ≫ rootRotate (θ := θ) R _) _ ≫ rootLanes _ R _ ≫
    ((α_ _ _ _).inv ≫ vertexBody κ₀ A κ₁ B κ₂ a b ▷ c) ▷ _ ≫ (α_ _ c _).hom ≫ (α_ _ _ _).hom

omit [RightRigidCategory C] in
/-- **A turned vertex in other objects.** -/
theorem turnedVertex_naturality {R K₀ A K₁ B K₂ R' K₀' A' K₁' B' K₂' : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (gR : R ⟶ R') (g₀ : K₀ ⟶ K₀')
    (gA : A ≅ A') (g₁ : K₁ ⟶ K₁') (gB : B ≅ B') (g₂ : K₂ ⟶ K₂')
    (κ₀ : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂' ⟶ 𝟙_ C) {a a' b b' c c' : C} (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c)
    (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    turnedVertex θ n ((tensor C).map g₀ ≫ κ₀) ((tensor C).map g₁ ≫ κ₁) ((tensor C).map g₂ ≫ κ₂)
        (k ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (gR.2 ⊗ₘ gR.1)))) =
      turnedVertex θ (n ≫ (gR ⊗ₘ (g₀ ⊗ₘ (gA.hom ⊗ₘ (g₁ ⊗ₘ (gB.hom ⊗ₘ g₂)))))) κ₀ κ₁ κ₂ k ≫
        (((tensor C).map gA.inv ⊗ₘ f) ⊗ₘ
          (((tensor C).map gB.inv ⊗ₘ g) ⊗ₘ (h ⊗ₘ 𝟙 _))) := by
  obtain ⟨G, hG⟩ : ∃ G, G = g₀ ⊗ₘ (gA.hom ⊗ₘ (g₁ ⊗ₘ (gB.hom ⊗ₘ g₂))) := ⟨_, rfl⟩
  have hbody : ((tensor C).map G ⊗ₘ 𝟙 (a ⊗ b)) ≫ vertexBody κ₀ A' κ₁ B' κ₂ a b ≫
      (((tensor C).map gA.inv ⊗ₘ f) ⊗ₘ ((tensor C).map gB.inv ⊗ₘ g)) =
      (𝟙 _ ⊗ₘ (f ⊗ₘ g)) ≫ vertexBody ((tensor C).map g₀ ≫ κ₀) A ((tensor C).map g₁ ≫ κ₁) B
          ((tensor C).map g₂ ≫ κ₂) a' b' := by
    rw [hG, ← id_tensorHom_id a b, reassoc_of% vertexBody_map, id_tensorHom,
      vertexBody_naturality]
    simp only [tensorHom_comp_tensorHom, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, id_tensorHom]
  simp only [turnedVertex, Category.assoc]
  rw [create_naturality_assoc _ ((f ⊗ₘ g) ⊗ₘ h), ← hG, rootRotate_naturality,
    ← Category.assoc n, create_map (n ≫ _) ((G ⊗ₘ gR)), Category.assoc,
    ← MonoidalCategory.id_tensorHom _ ((f ⊗ₘ g) ⊗ₘ h),
    ← CategoryTheory.Functor.map_id (tensor C), ← id_tensorHom_id,
    rootLanes_naturality_assoc, ← MonoidalCategory.tensorHom_id ((tensor C).map (G ⊗ₘ gR)),
    rootLanes_naturality_assoc]
  refine congrArg (k ≫ create _ _ ≫ rootLanes _ _ _ ≫ ·) ?_
  simp only [CategoryTheory.Functor.map_id, ← associator_naturality, ← associator_naturality_assoc,
    id_tensorHom_id]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
  simp only [Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, prod_id_fst, prod_id_snd]
  refine congrArg (· ⊗ₘ _) ?_
  rw [associator_inv_naturality_assoc, ← id_tensorHom_id (a ⊗ b) c,
    associator_inv_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hbody]

omit [RightRigidCategory C] in
/-- A turned vertex with a morphism on its root. -/
theorem turnedVertex_comp {R K₀ A K₁ B K₂ : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a b c X : C} (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c)
    (x : R.2 ⊗ R.1 ⟶ X) :
    k ≫ create (n ≫ rootRotate (θ := θ) R _) _ ≫ rootLanes _ R _ ≫
        (((α_ _ _ _).inv ≫ vertexBody κ₀ A κ₁ B κ₂ a b ▷ c) ⊗ₘ x) ≫ (α_ _ c _).hom ≫
          (α_ _ _ _).hom =
      turnedVertex θ n κ₀ κ₁ κ₂ k ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ x))) := by
  simp only [turnedVertex, Category.assoc, ← associator_naturality, ← associator_naturality_assoc,
    id_tensorHom_id, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp]

/-- **A turned vertex with its ends in other objects.** -/
theorem turnedVertex_window {R K₀ A K₁ B K₂ R' K₀' A' K₁' B' K₂' : C × C}
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (gR : R ⟶ R') (g₀ : K₀ ⟶ K₀')
    (gA : A ≅ A') (g₁ : K₁ ⟶ K₁') (gB : B ≅ B') (g₂ : K₂ ⟶ K₂')
    (κ₀ : (tensor C).obj K₀' ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁' ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂' ⟶ 𝟙_ C) {a a' b b' I Zb Zt c Zb' Zt' c' : C}
    (i : I ≅ (Zb ⊗ Zt) ⊗ c) (gb : Zb ≅ Zb') (gt : Zt ≅ Zt') (gc : c ≅ c')
    (et : Zt' ⊗ R'.2 ⟶ 𝟙_ C) (eb : Zb' ⊗ R'.1 ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c'ᘁ)
    (f : a ⟶ a') (g : b ⟶ b') {PA PB QA QB Q : C} (pA : (tensor C).obj A ⊗ a' ⟶ PA)
    (pB : (tensor C).obj B ⊗ b' ⟶ PB) (x : PA ⟶ QA) (y : PB ⟶ QB) (z : Iᘁ ⟶ Q) :
    ((k ≫ ((f ⊗ₘ g) ⊗ₘ gc.homᘁ)) ≫ create (n ≫ rootRotate (θ := θ) R _) _ ≫ rootLanes _ R _ ≫
        (((α_ _ _ _).inv ≫ vertexBody ((tensor C).map g₀ ≫ κ₀) A ((tensor C).map g₁ ≫ κ₁) B
            ((tensor C).map g₂ ≫ κ₂) a' b' ▷ _) ⊗ₘ
          (capTranspose θ ((gt.hom ⊗ₘ gR.2) ≫ et) ⊗ₘ capTranspose θ ((gb.hom ⊗ₘ gR.1) ≫ eb))) ≫
          (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ (pA ⊗ₘ (pB ⊗ₘ (windowIso i).hom))) ≫
            (x ⊗ₘ (y ⊗ₘ z)) =
      turnedVertex θ (n ≫ (gR ⊗ₘ (g₀ ⊗ₘ (gA.hom ⊗ₘ (g₁ ⊗ₘ (gB.hom ⊗ₘ g₂)))))) κ₀ κ₁ κ₂ k ≫
        ((((tensor C).map gA.inv ⊗ₘ f) ≫ pA ≫ x) ⊗ₘ ((((tensor C).map gB.inv ⊗ₘ g) ≫ pB ≫ y) ⊗ₘ
          ((𝟙 _ ⊗ₘ (capTranspose θ et ⊗ₘ capTranspose θ eb)) ≫
            (windowIso (i ≪≫ ((gb ⊗ᵢ gt) ⊗ᵢ gc))).hom ≫ z))) := by
  rw [capTranspose_naturality, capTranspose_naturality, ← windowIso_naturality]
  simp only [Category.assoc]
  have hc := turnedVertex_comp (θ := θ) n ((tensor C).map g₀ ≫ κ₀) ((tensor C).map g₁ ≫ κ₁)
    ((tensor C).map g₂ ≫ κ₂) (k ≫ ((f ⊗ₘ g) ⊗ₘ gc.homᘁ))
    ((gR.2 ≫ capTranspose θ et ≫ gt.homᘁ) ⊗ₘ (gR.1 ≫ capTranspose θ eb ≫ gb.homᘁ))
  have hn := turnedVertex_naturality (θ := θ) n gR g₀ gA g₁ gB g₂ κ₀ κ₁ κ₂ k f g (gc.homᘁ)
  simp only [Category.assoc] at hc
  rw [reassoc_of% hc]
  generalize turnedVertex θ n ((tensor C).map g₀ ≫ κ₀) ((tensor C).map g₁ ≫ κ₁)
    ((tensor C).map g₂ ≫ κ₂) (k ≫ ((f ⊗ₘ g) ⊗ₘ gc.homᘁ)) = L at hn ⊢
  generalize turnedVertex θ _ κ₀ κ₁ κ₂ k = L' at hn ⊢
  have h := hn =≫ (pA ≫ x ⊗ₘ (pB ≫ y ⊗ₘ ((𝟙 _ ⊗ₘ
    ((capTranspose θ et ≫ gt.homᘁ) ⊗ₘ (capTranspose θ eb ≫ gb.homᘁ))) ≫ (windowIso i).hom ≫ z)))
  simp only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.id_comp, Category.comp_id] at h ⊢
  exact h

end Generic

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal] {α : Type t} {obj : α → D} {obj' : α → C}

variable (e : ∀ x, F.obj (obj x) ≅ obj' x)

/-- The images of a pair of words read point by point. -/
def pairRowIso (w : Bool → List α) : (F.prod F).obj (wordPair obj w) ≅ wordPair obj' w :=
  Iso.prod (mapWordIso F e (w false)) (mapWordIso F e (w true))

/-- A pair of words beside an object read point by point. -/
def bundleRowIso (w : Bool → List α) {x : D} {y : C} (i : F.obj x ≅ y) :
    (tensor C).obj (wordPair obj' w) ⊗ y ≅ F.obj ((tensor D).obj (wordPair obj w) ⊗ x) :=
  ((tensor C).mapIso (pairRowIso F e w).symm ⊗ᵢ i.symm) ≪≫ besideIso F (wordPair obj w) x

/-- The image of the word of a vertex read point by point. -/
def rowWord {R K₀ A K₁ B K₂ : Bool → List α}
    (n : 𝟙_ (D × D) ⟶ wordPair obj R ⊗ (wordPair obj K₀ ⊗ (wordPair obj A ⊗ (wordPair obj K₁ ⊗
      (wordPair obj B ⊗ wordPair obj K₂))))) :
    𝟙_ (C × C) ⟶ wordPair obj' R ⊗ (wordPair obj' K₀ ⊗ (wordPair obj' A ⊗ (wordPair obj' K₁ ⊗
      (wordPair obj' B ⊗ wordPair obj' K₂)))) :=
  vertexWordImage F n ≫ ((pairRowIso F e R).hom ⊗ₘ ((pairRowIso F e K₀).hom ⊗ₘ
    ((pairRowIso F e A).hom ⊗ₘ ((pairRowIso F e K₁).hom ⊗ₘ
      ((pairRowIso F e B).hom ⊗ₘ (pairRowIso F e K₂).hom)))))

/-- Splitting a word in two commutes with reading its image point by point. -/
theorem map_appendIso_hom (l₁ l₂ : List α) :
    F.map (appendIso obj l₁ l₂).hom ≫ δ F _ _ ≫
        ((mapWordIso F e l₁).hom ⊗ₘ (mapWordIso F e l₂).hom) =
      (mapWordIso F e (l₁ ++ l₂)).hom ≫ (appendIso obj' l₁ l₂).hom := by
  rw [← cancel_mono (appendIso obj' l₁ l₂).inv, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← mapWordIso_append, ← Category.assoc, ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- Splitting a word in six commutes with reading its image point by point. -/
theorem map_sixSplit (l₁ l₂ l₃ l₄ l₅ l₆ : List α) :
    F.map (sixSplit obj l₁ l₂ l₃ l₄ l₅ l₆) ≫ δ F _ _ ≫ F.obj (wordObj obj l₁) ◁
        (δ F _ _ ≫ _ ◁ (δ F _ _ ≫ _ ◁ (δ F _ _ ≫ _ ◁ δ F _ _))) ≫
          ((mapWordIso F e l₁).hom ⊗ₘ ((mapWordIso F e l₂).hom ⊗ₘ ((mapWordIso F e l₃).hom ⊗ₘ
            ((mapWordIso F e l₄).hom ⊗ₘ ((mapWordIso F e l₅).hom ⊗ₘ
              (mapWordIso F e l₆).hom))))) =
      (mapWordIso F e (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆)))))).hom ≫
        sixSplit obj' l₁ l₂ l₃ l₄ l₅ l₆ := by
  have h : ∀ {X Y : D} {W W' : C} (l : List α) (f : X ⟶ Y) (g : F.obj Y ⟶ W)
      (I : F.obj X ⟶ W') (s : W' ⟶ W), F.map f ≫ g = I ≫ s →
      F.map (wordObj obj l ◁ f) ≫ δ F _ _ ≫ ((mapWordIso F e l).hom ⊗ₘ g) =
        (δ F _ _ ≫ ((mapWordIso F e l).hom ⊗ₘ I)) ≫ _ ◁ s := fun l f g I s h => by
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, h, Category.assoc,
      ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hs : ∀ (l l' : List α) {Y : D} {W : C} (f : wordObj obj l' ⟶ Y) (g : F.obj Y ⟶ W)
      (s : wordObj obj' l' ⟶ W), F.map f ≫ g = (mapWordIso F e l').hom ≫ s →
      F.map ((appendIso obj l l').hom ≫ wordObj obj l ◁ f) ≫ δ F _ _ ≫
          ((mapWordIso F e l).hom ⊗ₘ g) =
        (mapWordIso F e (l ++ l')).hom ≫ (appendIso obj' l l').hom ≫ _ ◁ s :=
    fun l l' Y W f g s hf => by
    rw [F.map_comp, Category.assoc, h l f g _ s hf, Category.assoc,
      reassoc_of% map_appendIso_hom F e]
  have h' := hs l₁ _ _ _ _ (hs l₂ _ _ _ _ (hs l₃ _ _ _ _ (hs l₄ _ _ _ _
    (map_appendIso_hom F e l₅ l₆))))
  rw [sixSplit, sixSplit, ← h']
  simp only [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.assoc]

/-- **The image of a word split in six, read point by point.** -/
theorem rowWord_sixSplit {R K₀ A K₁ B K₂ : Bool → List α}
    (f : ∀ top,
      𝟙_ D ⟶ wordObj obj (R top ++ (K₀ top ++ (A top ++ (K₁ top ++ (B top ++ K₂ top)))))) :
    rowWord F e ((f false ≫ sixSplit obj (R false) (K₀ false) (A false) (K₁ false) (B false)
        (K₂ false), f true ≫ sixSplit obj (R true) (K₀ true) (A true) (K₁ true) (B true)
          (K₂ true)) : 𝟙_ (D × D) ⟶ _) =
      ((ε F ≫ F.map (f false) ≫ (mapWordIso F e _).hom) ≫
          sixSplit obj' (R false) (K₀ false) (A false) (K₁ false) (B false) (K₂ false),
        (ε F ≫ F.map (f true) ≫ (mapWordIso F e _).hom) ≫
          sixSplit obj' (R true) (K₀ true) (A true) (K₁ true) (B true) (K₂ true)) := by
  refine Prod.ext ?_ ?_
  · simp only [Category.assoc, ← map_sixSplit F e]
    simp [rowWord, vertexWordImage, wordImage, vertexTailIso, pairRowIso, F.map_comp]
  · simp only [Category.assoc, ← map_sixSplit F e]
    simp [rowWord, vertexWordImage, wordImage, vertexTailIso, pairRowIso, F.map_comp]

end Rows

namespace Splittings.Vacuum

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  {α : Type t} {pt : α → M × Bool} {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x))

/-- The end of a leg: the strings beside the old label read in a junction. -/
def legEnd (w : Bool → List α) {a a' : M}
    (j : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) w) ⊗
      simpleObj T a).carrier a') :
    (tensor C).obj (wordPair (fun x => pointColour S (pt x)) w) ⊗ S a ⟶ S a' :=
  letI := ν.realMonoidal
  (bundleRowIso (realFunctor T S) (fun x => e (pt x)) w (realSimpleIso T S a)).hom ≫ realProj S j

/-- The end of the root: the transposed nested caps in the window, read in a junction. -/
def rootEnd (w : Bool → List α) {c u : M}
    (j : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) w) ⊗
      simpleObj T c).carrier u) :
    (S c)ᘁ ⊗ (wordObj (fun x => pointColour S (pt x)) ((w true).map τ).reverse ⊗
      wordObj (fun x => pointColour S (pt x)) ((w false).map τ).reverse) ⟶ (S u)ᘁ :=
  letI := ν.realMonoidal
  (𝟙 _ ⊗ₘ (capTranspose θ (nestedEval (pointCap θ S) hτ (w true) []) ⊗ₘ
      capTranspose θ (nestedEval (pointCap θ S) hτ (w false) []))) ≫
    (windowIso (bundleRowIso (realFunctor T S) (fun x => e (pt x)) w
      (realSimpleIso T S c)).symm).hom ≫ (realIncl S j)ᘁ

/-- **A bent open vertex of words of points.** -/
theorem splitBend_openFamily (hθ : TensorCat.IsRibbon θ)
    (hev : letI := ν.realMonoidal
      ∀ p, μ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup p)) ≫ η (realFunctor T S) =
        ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ pointCap θ S p)
    {wR wA wB : Bool → List α} {w₀ w₁ w₂ : List α}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ wordPair (fun x => pointObj T (pt x))
        (fun top => ((wR top).map τ).reverse) ⊗
      (wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₀.map τ else w₀) ⊗
        (wordPair (fun x => pointObj T (pt x)) wA ⊗
          (wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₁.map τ else w₁) ⊗
            (wordPair (fun x => pointObj T (pt x)) wB ⊗
              wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₂.map τ else w₂))))))
    {a b c a' b' u : M} (ψ : T.V a b c)
    (jr : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wR) ⊗
      simpleObj T c).carrier u)
    (j₁ : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wA) ⊗
      simpleObj T a).carrier a')
    (j₂ : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wB) ⊗
      simpleObj T b).carrier b') :
    letI := B.braidedCategory
    letI := ν.realMonoidal
    splitBend (realMap S ((tensor T.Obj).obj _ ◁ splitting ψ ≫
        (openFamily B _ (bundleCap hτ B wR) n (rimCap hτ B w₀) (rimCap hτ B w₁)
          (rimCap hτ B w₂)).app (simpleObj T a) (simpleObj T b)) ≫ σ.realSplit _ _) ≫
        (realProj S j₁ ⊗ₘ (realProj S j₂ ⊗ₘ (realIncl S jr)ᘁ)) =
      turnedVertex θ (rowWord (realFunctor T S) (fun x => e (pt x)) n)
          (rimEval (pointCap θ S) hτ w₀) (rimEval (pointCap θ S) hτ w₁)
          (rimEval (pointCap θ S) hτ w₂) (η_ (S c) (S c)ᘁ ≫ σ.split a b c ψ ▷ (S c)ᘁ) ≫
        (ν.legEnd e wA j₁ ⊗ₘ (ν.legEnd e wB j₂ ⊗ₘ ν.rootEnd e hτ wR jr)) := by
  let _ := B.braidedCategory
  let _ := ν.realMonoidal
  let _ := ν.realBraided
  have h := splitBend_map_openVertex (realFunctor T S) hθ
    (Z := wordPair (fun x => pointObj T (pt x)) wR) (nestedCap hτ (wR false) [])
    (nestedCap hτ (wR true) []) n (rimCap hτ B w₀) (rimCap hτ B w₁) (rimCap hτ B w₂) (splitting ψ)
  refine (congrArg (· ≫ _) h).trans ?_
  have hN : ∀ w : List α, mapCap (realFunctor T S) (nestedCap hτ w []) =
      ((mapWordIso (realFunctor T S) (fun x => e (pt x)) w).hom ⊗ₘ
        (mapWordIso (realFunctor T S) (fun x => e (pt x)) (w.map τ).reverse).hom) ≫
      nestedEval (pointCap θ S) hτ w [] :=
    fun w => map_nestedCap (realFunctor T S) e hev hτ w []
  have hR : ∀ w : List α, capImage (realFunctor T S) (rimCap hτ B w) =
      (tensor C).map (pairRowIso (realFunctor T S) (fun x => e (pt x))
          fun top => bif top then w.map τ else w).hom ≫
        rimEval (pointCap θ S) hτ w :=
    map_rimCap (realFunctor T S) e hev hτ B (fun Y Z => Functor.LaxBraided.braided Y Z)
  have hk : (realFunctor T S).map (splitting ψ) ≫
      δ (realFunctor T S) (simpleObj T a) (simpleObj T b) =
      (realSimpleIso T S c).hom ≫ σ.split a b c ψ ≫
        ((realSimpleIso T S a).inv ⊗ₘ (realSimpleIso T S b).inv) := by
    refine (Iso.inv_comp_eq _).1 ?_
    refine (cancel_mono (realSimpleIso T S a ⊗ᵢ realSimpleIso T S b).hom).1 ?_
    simp only [Category.assoc, tensorIso_hom, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (σ.realIncl_realMap_splitting ψ))
  have hη : η_ ((realFunctor T S).obj (simpleObj T c)) ((realFunctor T S).obj (simpleObj T c))ᘁ ≫
      ((realFunctor T S).map (splitting ψ) ≫
        δ (realFunctor T S) (simpleObj T a) (simpleObj T b)) ▷ _ =
      (η_ (S c) (S c)ᘁ ≫ σ.split a b c ψ ▷ _) ≫
        (((realSimpleIso T S a).inv ⊗ₘ (realSimpleIso T S b).inv) ⊗ₘ
          (realSimpleIso T S c).homᘁ) := by
    have hb : ∀ {X Y W W' : C} (p : X ⟶ Y) (g : Y ⟶ W) (i : W ⟶ W'),
        η_ X Xᘁ ≫ (p ≫ g ≫ i) ▷ Xᘁ = (η_ Y Yᘁ ≫ g ▷ Yᘁ) ≫ (i ⊗ₘ pᘁ) := fun p g i => by
      simp only [comp_whiskerRight, Category.assoc, tensorHom_def',
        ← coevaluation_comp_rightAdjointMate_assoc, whisker_exchange_assoc]
    rw [hk]
    exact hb _ _ _
  let P := fun w => pairRowIso (realFunctor T S) (fun x => e (pt x)) w
  have key := turnedVertex_window (θ := θ) (vertexWordImage (realFunctor T S) n)
    (P fun top => ((wR top).map τ).reverse).hom (P fun top => bif top then w₀.map τ else w₀).hom
    (P wA) (P fun top => bif top then w₁.map τ else w₁).hom (P wB)
    (P fun top => bif top then w₂.map τ else w₂).hom (rimEval (pointCap θ S) hτ w₀)
    (rimEval (pointCap θ S) hτ w₁) (rimEval (pointCap θ S) hτ w₂)
    (inputIso (realFunctor T S) (wordPair (fun x => pointObj T (pt x)) wR) (simpleObj T c))
    (mapWordIso (realFunctor T S) (fun x => e (pt x)) (wR false))
    (mapWordIso (realFunctor T S) (fun x => e (pt x)) (wR true)) (realSimpleIso T S c)
    (nestedEval (pointCap θ S) hτ (wR true) []) (nestedEval (pointCap θ S) hτ (wR false) [])
    (η_ (S c) (S c)ᘁ ≫ σ.split a b c ψ ▷ (S c)ᘁ) (realSimpleIso T S a).inv
    (realSimpleIso T S b).inv
    (besideIso (realFunctor T S) (wordPair (fun x => pointObj T (pt x)) wA) (simpleObj T a)).hom
    (besideIso (realFunctor T S) (wordPair (fun x => pointObj T (pt x)) wB) (simpleObj T b)).hom
    (realProj S j₁) (realProj S j₂) ((realIncl S jr)ᘁ)
  refine Eq.trans ?_ (key.trans ?_)
  · erw [← hη, ← hR w₀, ← hR w₁, ← hR w₂, ← hN (wR true), ← hN (wR false)]
    rfl
  · have hw : inputIso (realFunctor T S) (wordPair (fun x => pointObj T (pt x)) wR)
          (simpleObj T c) ≪≫
        ((mapWordIso (realFunctor T S) (fun x => e (pt x)) (wR false) ⊗ᵢ
          mapWordIso (realFunctor T S) (fun x => e (pt x)) (wR true)) ⊗ᵢ realSimpleIso T S c) =
        (bundleRowIso (realFunctor T S) (fun x => e (pt x)) wR (realSimpleIso T S c)).symm := by
      refine Iso.ext ?_
      simp only [bundleRowIso, besideIso, pairRowIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, tensorIso_inv, Category.assoc]
      rfl
    erw [hw]
    exact congrArg (_ ≫ ·) (congrArg₂ (· ⊗ₘ ·) (Category.assoc _ _ _).symm
      (congrArg (· ⊗ₘ _) (Category.assoc _ _ _).symm))

/-- The cup of a pair of points, read point by point. -/
theorem map_cupAt
    (hcup : letI := ν.realMonoidal
      ∀ p, ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p) (x : α) :
    letI := ν.realMonoidal
    ε (realFunctor T S) ≫ (realFunctor T S).map (cupAt hτ x) ≫
        δ (realFunctor T S) (pointObj T (pt x)) (pointObj T (pt (τ x))) ≫
          ((e (pt x)).hom ⊗ₘ (e (pt (τ x))).hom) =
      pointCup θ S (pt x) ≫
        pointColour S (pt x) ◁ eqToHom (congrArg (pointColour S) (hτ x)).symm := by
  let _ := ν.realMonoidal
  have key : ∀ (p q : M × Bool) (h : q = opposite p),
      ε (realFunctor T S) ≫ (realFunctor T S).map
          (Modular.cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) h.symm)) ≫
        δ (realFunctor T S) (pointObj T p) (pointObj T q) ≫ ((e p).hom ⊗ₘ (e q).hom) =
      pointCup θ S p ≫ pointColour S p ◁ eqToHom (congrArg (pointColour S) h.symm) := by
    rintro p _ rfl
    simpa using hcup p
  exact key _ _ (hτ x)

section Net

variable {D : Type w} {V E F P : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  (lab : P → M)

/-- The word of a vertex of selected curves, point by point in the category. -/
def netRowWord (r : D) (out : Bool) :
    𝟙_ (C × C) ⟶ wordPair (fun x => pointColour S (pointLabel L lab x))
        (fun top => ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse) ⊗
      (wordPair (fun x => pointColour S (pointLabel L lab x)) (cornerSheet L act r out 0) ⊗
        (wordPair (fun x => pointColour S (pointLabel L lab x))
            (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))) ⊗
          (wordPair (fun x => pointColour S (pointLabel L lab x)) (cornerSheet L act r out 1) ⊗
            (wordPair (fun x => pointColour S (pointLabel L lab x))
                (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) ⊗
              wordPair (fun x => pointColour S (pointLabel L lab x))
                (cornerSheet L act r out 2))))) :=
  letI := ν.realMonoidal
  rowWord (realFunctor T S) (fun x => e (pointLabel L lab x)) (vertexCups L act dir lab r out)

/-- **The word of a vertex of selected curves** is made of cups of its chords. -/
theorem exists_isCups_netRowWord
    (hcup : letI := ν.realMonoidal
      ∀ p, ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) :
    letI := ν.realMonoidal
    ∃ f : ∀ top, 𝟙_ C ⟶ wordObj (fun x => pointColour S (pointLabel L lab x))
        (vertexWord L act dir r out top),
      (∀ top, IsCups (vertexChord L out) (fun x => pointCup θ S (pointLabel L lab x) ≫
          pointColour S (pointLabel L lab x) ◁
            eqToHom (congrArg (pointColour S) (pointLabel_vertexChord lab out x)).symm)
          (vertexWord L act dir r out top) (f top)) ∧
        ν.netRowWord e L act dir lab r out =
          (f false ≫ sixSplit _ _ _ _ _ _ _, f true ≫ sixSplit _ _ _ _ _ _ _) := by
  let _ := ν.realMonoidal
  exact ⟨fun top => ε (realFunctor T S) ≫ (realFunctor T S).map
      (wordCups (pointLabel_vertexChord lab out) (vertexWord L act dir r out top)) ≫
        (mapWordIso (realFunctor T S) (fun x => e (pointLabel L lab x)) _).hom,
    fun top => IsCups.map_functor (realFunctor T S) (fun x => e (pointLabel L lab x))
      (map_cupAt ν e (pointLabel_vertexChord lab out) hcup)
      (isCups_vertexCups hdir hr hout top).2,
    rowWord_sixSplit (realFunctor T S) (fun x => e (pointLabel L lab x))
      (fun top => wordCups (pointLabel_vertexChord lab out) (vertexWord L act dir r out top))⟩

/-- **A bent vertex of selected curves.** The realised family at a root on an old vector, bent
and read in junctions, is the turned vertex of signed points followed by the three end maps. -/
theorem splitBend_netFamily (hθ : TensorCat.IsRibbon θ)
    (hev : letI := ν.realMonoidal
      ∀ p, μ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup p)) ≫ η (realFunctor T S) =
        ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ pointCap θ S p)
    (r : D) {a b c a' b' u : M} (ψ : T.V a b c)
    (jr : (netBundle L act dir T lab (Γ.edge r) ⊗ simpleObj T c).carrier u)
    (j₁ : (netBundle L act dir T lab (Γ.edge (Γ.firstLeg dir r)) ⊗ simpleObj T a).carrier a')
    (j₂ : (netBundle L act dir T lab (Γ.edge (Γ.secondLeg dir r)) ⊗ simpleObj T b).carrier b') :
    letI := ν.realMonoidal
    splitBend (realMap S (netBundle L act dir T lab (Γ.edge r) ◁ splitting ψ ≫
        (netFamily L act dir lab B r false).app (simpleObj T a) (simpleObj T b)) ≫
          σ.realSplit _ _) ≫
        (realProj S j₁ ⊗ₘ (realProj S j₂ ⊗ₘ (realIncl S jr)ᘁ)) =
      turnedVertex θ (ν.netRowWord e L act dir lab r false)
          (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 0))
          (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 1))
          (rimEval (pointCap θ S) (pointLabel_joinPoint lab) (cornerWord L act r false 2))
          (η_ (S c) (S c)ᘁ ≫ σ.split a b c ψ ▷ (S c)ᘁ) ≫
        (ν.legEnd e (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))) j₁ ⊗ₘ
          (ν.legEnd e (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) j₂ ⊗ₘ
            ν.rootEnd e (pointLabel_joinPoint lab) (bundleWord L act dir (Γ.edge r)) jr)) :=
  ν.splitBend_openFamily e (pointLabel_joinPoint lab) hθ hev
    (vertexCups L act dir lab r false) ψ jr j₁ j₂

end Net

end Splittings.Vacuum

end LatticeConjectures.Skein
