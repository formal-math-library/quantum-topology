/-
The entry of a visit at an open vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitState
import Canon.Lemmas.LatticeConjectures.Modular.PlanarCoupon
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone

/-!
# The entry of a visit

A visit comes into an open vertex at one of the three sides.  Before anything is passed the words
of the vertex are the one point at that side, so the vertex with the end is the creation of the
pair of that point, the point put in its bundle and the end moved in front of the legs.

## Main results

* `LatticeConjectures.Modular.endVertex_entry_fst`,
  `LatticeConjectures.Modular.endVertex_entry_snd`,
  `LatticeConjectures.Modular.endVertex_entry_root`: the entry by either leg and by the root edge.
-/

open CategoryTheory MonoidalCategory FusionTheory BraidSlide Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe v u

namespace LatticeConjectures.Modular

section Sheeted

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {q k : C × C} {S : C}

/-- The open vertex with the end in front and one word on the first leg. -/
theorem frontVertex_fst (e : (tensor C).obj q ≅ S) (m : 𝟙_ (C × C) ⟶ q ⊗ k) (a b : C) :
    frontVertex (R := 𝟙_ (C × C)) (K₀ := 𝟙_ (C × C)) (A := k) (K₁ := 𝟙_ (C × C))
      (B := 𝟙_ (C × C)) (K₂ := 𝟙_ (C × C)) e
      (m ≫ (λ_ (q ⊗ k)).inv ≫ 𝟙_ (C × C) ◁ (q ◁ ((ρ_ k).inv ≫ k ◁ ((λ_ _).inv ≫
        𝟙_ (C × C) ◁ (λ_ _).inv) ≫ (λ_ _).inv)))
      (η (tensor C)) (η (tensor C)) (η (tensor C)) a b =
    (create m (a ⊗ b) ≫ split q k (a ⊗ b) ≫ e.hom ▷ _ ≫ S ◁
      ((α_ _ a b).inv ≫ _ ◁ ((λ_ b).inv ≫ ε (tensor C) ▷ b ≫ (ρ_ _).inv))) ≫
        (λ_ _).inv ≫ ε (tensor C) ▷ _ := by
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨k₁, k₂⟩ := k
  have hl : ∀ X : C × C, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  have hr : ∀ X : C × C, (ρ_ X).inv = ((ρ_ X.1).inv, (ρ_ X.2).inv) := fun _ => rfl
  simp only [frontVertex, markedVertex, create, split, vertexBody, capFirst, capLast, passFirst,
    half, tensor_obj, tensor_map, tensor_ε, tensor_η, tensor_δ, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, hl, hr,
    prodMonoidal_whiskerLeft, prod_comp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right, braiding_inv_tensorUnit_left,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- The open vertex with the end in front and one word on the second leg. -/
theorem frontVertex_snd (e : (tensor C).obj q ≅ S) (m : 𝟙_ (C × C) ⟶ q ⊗ k) (a b : C) :
    frontVertex (R := 𝟙_ (C × C)) (K₀ := 𝟙_ (C × C)) (A := 𝟙_ (C × C)) (K₁ := 𝟙_ (C × C))
      (B := k) (K₂ := 𝟙_ (C × C)) e
      (m ≫ (λ_ (q ⊗ k)).inv ≫ 𝟙_ (C × C) ◁ (q ◁ ((ρ_ k).inv ≫ (λ_ _).inv ≫
        _ ◁ ((λ_ _).inv ≫ _ ◁ (λ_ _).inv))))
      (η (tensor C)) (η (tensor C)) (η (tensor C)) a b =
    (create m (a ⊗ b) ≫ split q k (a ⊗ b) ≫ e.hom ▷ _ ≫ S ◁
      ((α_ _ a b).inv ≫ (half k a).hom ▷ b ≫ (α_ a _ b).hom ≫
        (((λ_ a).inv ≫ ε (tensor C) ▷ a) ⊗ₘ (ρ_ _).inv))) ≫
        (λ_ _).inv ≫ ε (tensor C) ▷ _ := by
  rw [← whisker_exchange]
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨k₁, k₂⟩ := k
  have hl : ∀ X : C × C, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  have hr : ∀ X : C × C, (ρ_ X).inv = ((ρ_ X.1).inv, (ρ_ X.2).inv) := fun _ => rfl
  simp only [frontVertex, markedVertex, create, split, vertexBody, capFirst, capLast, passFirst,
    half, tensor_obj, tensor_map, tensor_ε, tensor_η, tensor_δ, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, hl, hr,
    prodMonoidal_whiskerLeft, prod_comp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right, braiding_inv_tensorUnit_left,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- The open vertex with the end in front and one word on the root edge. -/
theorem frontVertex_root {R : C × C} (e : (tensor C).obj q ≅ S) (m : 𝟙_ (C × C) ⟶ R ⊗ q)
    (a b : C) :
    frontVertex (R := R) (K₀ := 𝟙_ (C × C)) (A := 𝟙_ (C × C)) (K₁ := 𝟙_ (C × C))
      (B := 𝟙_ (C × C)) (K₂ := 𝟙_ (C × C)) e
      (m ≫ R ◁ ((ρ_ q).inv ≫ q ◁ ((λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫
        _ ◁ ((λ_ _).inv ≫ _ ◁ (λ_ _).inv)))))
      (η (tensor C)) (η (tensor C)) (η (tensor C)) a b =
    create m (a ⊗ b) ≫ split R q (a ⊗ b) ≫ (tensor C).obj R ◁ (e.hom ▷ _ ≫ S ◁
      (((λ_ a).inv ≫ ε (tensor C) ▷ a) ⊗ₘ
        ((λ_ b).inv ≫ ε (tensor C) ▷ b ≫ (ρ_ _).inv))) := by
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨r₁, r₂⟩ := R
  have hl : ∀ X : C × C, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  have hr : ∀ X : C × C, (ρ_ X).inv = ((ρ_ X.1).inv, (ρ_ X.2).inv) := fun _ => rfl
  simp only [frontVertex, markedVertex, create, split, vertexBody, capFirst, capLast, passFirst,
    half, tensor_obj, tensor_map, tensor_ε, tensor_η, tensor_δ, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, hl, hr,
    prodMonoidal_whiskerLeft, prod_comp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- An empty bundle capped against an empty bundle is nothing. -/
theorem cap_empty_words {X Y : C} (f : X ⟶ (tensor C).obj (𝟙_ (C × C)) ⊗ Y) :
    (λ_ (𝟙_ C)).inv ▷ X ≫ (𝟙_ C ⊗ 𝟙_ C) ◁ f ≫ (α_ _ _ _).inv ≫
        (μ (tensor C) (𝟙_ (C × C)) (𝟙_ (C × C)) ≫
          (tensor C).map (Y := 𝟙_ (C × C)) ((λ_ (𝟙_ C)).hom, (λ_ (𝟙_ C)).hom) ≫
            η (tensor C)) ▷ Y ≫ (λ_ Y).hom =
      (λ_ X).hom ≫ f ≫ η (tensor C) ▷ Y ≫ (λ_ Y).hom := by
  rw [← whisker_exchange_assoc]
  simp only [tensor_μ, tensorμ, tensor_η, tensor_map, prodMonoidal_tensorUnit,
    braiding_tensorUnit_left]
  monoidal

/-- A created word read as a point and a bundle. -/
theorem create_split_eq {P : C} (e : (tensor C).obj q ≅ S) (m : 𝟙_ (C × C) ⟶ q ⊗ k)
    {n : 𝟙_ C ⟶ S ⊗ P} {g : P ⟶ (tensor C).obj k}
    (h : ε (tensor C) ≫ (tensor C).map m ≫ δ (tensor C) q k ≫ e.hom ▷ _ = n ≫ S ◁ g) (X : C) :
    create m X ≫ split q k X ≫ e.hom ▷ _ =
      (λ_ X).inv ≫ n ▷ X ≫ (α_ S P X).hom ≫ S ◁ g ▷ X := by
  rw [create, split, ← associator_naturality_middle]
  simp only [Category.assoc]
  rw [← associator_naturality_left, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  simp only [Category.assoc, h]

/-- A pair created in front of two objects, its second point past the first object, is the pair
created behind the first object once the first point has passed it as well. -/
theorem create_pair_pass {P Q : C} (t : Bool) (n : 𝟙_ C ⟶ S ⊗ P) (g : P ⟶ Q)
    {a A b B : C} (u : a ⟶ A) (w : Q ⊗ b ⟶ B) {h : Q ⊗ a ⟶ a ⊗ Q}
    (hg : g ▷ a ≫ h = (BraidSlide.crossing t P a).hom ≫ a ◁ g) :
    (u ⊗ₘ ((λ_ b).inv ≫ n ▷ b ≫ (α_ S P b).hom ≫ S ◁ (g ▷ b ≫ w))) ≫
        (BraidSlide.pass t S A B).inv =
      (λ_ (a ⊗ b)).inv ≫ n ▷ (a ⊗ b) ≫ (α_ S P (a ⊗ b)).hom ≫ S ◁ g ▷ (a ⊗ b) ≫
        S ◁ ((α_ Q a b).inv ≫ h ▷ b ≫ (α_ a Q b).hom ≫ (u ⊗ₘ w)) := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  symm
  have h1 : n ▷ a ≫ (BraidSlide.crossing t (S ⊗ P) a).hom =
      (BraidSlide.crossing t (𝟙_ C) a).hom ≫ a ◁ n :=
    BraidSlide.crossing_naturality_left t n a
  have h2 : (BraidSlide.crossing t (𝟙_ C) a).hom = (λ_ a).hom ≫ (ρ_ a).inv := by
    cases t
    · simp [BraidSlide.crossing]
    · simp [BraidSlide.crossing]
  rw [BraidSlide.crossing_tensor_left, h2] at h1
  calc
    _ = 𝟙 _ ⊗≫ n ▷ a ▷ b ⊗≫ S ◁ (g ▷ a ≫ h) ▷ b ⊗≫ S ◁ ((a ◁ w ≫ u ▷ B)) ≫
        (BraidSlide.pass t S A B).hom := by
      rw [tensorHom_def' u w]; monoidal
    _ = 𝟙 _ ⊗≫ n ▷ a ▷ b ⊗≫ S ◁ (BraidSlide.crossing t P a).hom ▷ b ⊗≫
        (S ◁ a ◁ ((g ▷ b) ≫ w) ≫ (BraidSlide.pass t S a B).hom ≫ u ▷ (S ⊗ B)) := by
      rw [hg, ← BraidSlide.pass_naturality_passed]; monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ a ≫ (α_ S P a).hom ≫ S ◁ (BraidSlide.crossing t P a).hom ≫
        (α_ S a P).inv ≫ (BraidSlide.crossing t S a).hom ▷ P ≫ (α_ a S P).hom) ▷ b ⊗≫
          a ◁ S ◁ ((g ▷ b) ≫ w) ⊗≫ u ▷ (S ⊗ B) := by
      rw [BraidSlide.pass_naturality_assoc]
      simp only [BraidSlide.pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      monoidal
    _ = _ := by
      rw [h1, tensorHom_def']; monoidal

/-- One pair with a point of the bottom sheet on either side. -/
theorem create_pair_bottom {Z P : C} (n : 𝟙_ C ⟶ Z ⊗ P) :
    ε (tensor C) ≫ (tensor C).map (X := 𝟙_ (C × C)) (Y := (Z, 𝟙_ C) ⊗ (P ⊗ 𝟙_ C, 𝟙_ C))
        (n ≫ Z ◁ (ρ_ P).inv, (λ_ (𝟙_ C)).inv) ≫
      δ (tensor C) (Z, 𝟙_ C) (P ⊗ 𝟙_ C, 𝟙_ C) ≫ (ρ_ Z).hom ▷ _ =
      n ≫ Z ◁ ((ρ_ P).inv ≫ (ρ_ _).inv) := by
  simp only [tensor_ε, tensor_map, tensor_δ, tensor_obj, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, braiding_inv_tensorUnit_left]
  monoidal

/-- One pair with a point of the top sheet on either side. -/
theorem create_pair_top {Z P : C} (n : 𝟙_ C ⟶ Z ⊗ P) :
    ε (tensor C) ≫ (tensor C).map (X := 𝟙_ (C × C)) (Y := (𝟙_ C, Z) ⊗ (𝟙_ C, P ⊗ 𝟙_ C))
        ((λ_ (𝟙_ C)).inv, n ≫ Z ◁ (ρ_ P).inv) ≫
      δ (tensor C) (𝟙_ C, Z) (𝟙_ C, P ⊗ 𝟙_ C) ≫ (λ_ Z).hom ▷ _ =
      n ≫ Z ◁ ((ρ_ P).inv ≫ (λ_ _).inv) := by
  simp only [tensor_ε, tensor_map, tensor_δ, tensor_obj, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, braiding_inv_tensorUnit_right]
  monoidal

/-- One point of the top sheet passes over. -/
theorem half_top (P a : C) :
    ((ρ_ P).inv ≫ (λ_ (P ⊗ 𝟙_ C)).inv) ▷ a ≫ (half (𝟙_ C, P ⊗ 𝟙_ C) a).hom =
      (β_ P a).hom ≫ a ◁ ((ρ_ P).inv ≫ (λ_ _).inv) := by
  simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right]
  monoidal

/-- One point of the bottom sheet passes under. -/
theorem half_bottom (P a : C) :
    ((ρ_ P).inv ≫ (ρ_ (P ⊗ 𝟙_ C)).inv) ▷ a ≫ (half (P ⊗ 𝟙_ C, 𝟙_ C) a).hom =
      (β_ a P).inv ≫ a ◁ ((ρ_ P).inv ≫ (ρ_ _).inv) := by
  simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, BraidedCategory.braiding_tensor_right_inv, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right]
  monoidal

omit [BraidedCategory C] in
/-- A word created behind a bundle and capped against it is a change of the bundle. -/
theorem capped_create {P W V Q X Y : C} (s : P ⟶ W) (n : 𝟙_ C ⟶ V ⊗ Q) (κ : W ⊗ V ⟶ 𝟙_ C)
    (G : Q ⊗ X ⟶ Y) :
    s ▷ X ≫ W ◁ ((λ_ X).inv ≫ n ▷ X ≫ (α_ V Q X).hom ≫ V ◁ G) ≫ (α_ _ _ _).inv ≫
        κ ▷ Y ≫ (λ_ Y).hom =
      ((ρ_ P).inv ≫ s ▷ 𝟙_ C ≫ W ◁ n ≫ (α_ W V Q).inv ≫ κ ▷ Q ≫ (λ_ Q).hom) ▷ X ≫ G := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

/-- A bundle of one point of the bottom sheet capped against the creation of that sheet. -/
theorem capped_pair_bottom {Z P P' : C} (n : 𝟙_ C ⟶ (P' ⊗ 𝟙_ C) ⊗ Z)
    (κ : (P ⊗ 𝟙_ C) ⊗ (P' ⊗ 𝟙_ C) ⟶ 𝟙_ C) :
    ((ρ_ P).inv ≫ ((ρ_ P).inv ≫ (ρ_ (P ⊗ 𝟙_ C)).inv) ▷ 𝟙_ C ≫
        ((P ⊗ 𝟙_ C) ⊗ 𝟙_ C) ◁ (ε (tensor C) ≫ (tensor C).map (X := 𝟙_ (C × C))
          (Y := (P' ⊗ 𝟙_ C, 𝟙_ C) ⊗ (Z, 𝟙_ C)) (n, (λ_ (𝟙_ C)).inv) ≫
            δ (tensor C) (P' ⊗ 𝟙_ C, 𝟙_ C) (Z, 𝟙_ C)) ≫ (α_ _ _ _).inv ≫
        (μ (tensor C) (P ⊗ 𝟙_ C, 𝟙_ C) (P' ⊗ 𝟙_ C, 𝟙_ C) ≫
          (tensor C).map (Y := 𝟙_ (C × C)) (κ, (λ_ (𝟙_ C)).hom) ≫ η (tensor C)) ▷ _ ≫
        (λ_ _).hom) ≫ (ρ_ Z).hom =
      (ρ_ P).inv ≫ (ρ_ P).inv ▷ 𝟙_ C ≫ (P ⊗ 𝟙_ C) ◁ n ≫ (α_ _ _ _).inv ≫ κ ▷ Z ≫
        (λ_ Z).hom := by
  simp only [tensor_ε, tensor_η, tensor_μ, tensorμ, tensor_map, tensor_δ, tensor_obj, tensorδ,
    prodMonoidal_tensorUnit, prodMonoidal_tensorObj, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_left]
  monoidal

/-- A bundle of one point of the top sheet capped against the creation of that sheet. -/
theorem capped_pair_top {Z P P' : C} (n : 𝟙_ C ⟶ (P' ⊗ 𝟙_ C) ⊗ Z)
    (κ : (P ⊗ 𝟙_ C) ⊗ (P' ⊗ 𝟙_ C) ⟶ 𝟙_ C) :
    ((ρ_ P).inv ≫ ((ρ_ P).inv ≫ (λ_ (P ⊗ 𝟙_ C)).inv) ▷ 𝟙_ C ≫
        (𝟙_ C ⊗ (P ⊗ 𝟙_ C)) ◁ (ε (tensor C) ≫ (tensor C).map (X := 𝟙_ (C × C))
          (Y := (𝟙_ C, P' ⊗ 𝟙_ C) ⊗ (𝟙_ C, Z)) ((λ_ (𝟙_ C)).inv, n) ≫
            δ (tensor C) (𝟙_ C, P' ⊗ 𝟙_ C) (𝟙_ C, Z)) ≫ (α_ _ _ _).inv ≫
        (μ (tensor C) (𝟙_ C, P ⊗ 𝟙_ C) (𝟙_ C, P' ⊗ 𝟙_ C) ≫
          (tensor C).map (Y := 𝟙_ (C × C)) ((λ_ (𝟙_ C)).hom, κ) ≫ η (tensor C)) ▷ _ ≫
        (λ_ _).hom) ≫ (λ_ Z).hom =
      (ρ_ P).inv ≫ (ρ_ P).inv ▷ 𝟙_ C ≫ (P ⊗ 𝟙_ C) ◁ n ≫ (α_ _ _ _).inv ≫ κ ▷ Z ≫
        (λ_ Z).hom := by
  simp only [tensor_ε, tensor_η, tensor_μ, tensorμ, tensor_map, tensor_δ, tensor_obj, tensorδ,
    prodMonoidal_tensorUnit, prodMonoidal_tensorObj, braiding_tensorUnit_right,
    braiding_inv_tensorUnit_right]
  monoidal

end Sheeted

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding)

/-- Capping an empty root bundle is forgetting it. -/
theorem capRoot_empty {X Y : T.Obj}
    (f : letI := B.braidedCategory
      X ⟶ (tensor T.Obj).obj
          (pointsPair T pt (fun top => (((fun _ => []) top).map σ).reverse)) ⊗ Y) :
    letI := B.braidedCategory
    emptyBundle pt (w := fun _ => []) rfl ▷ X ≫ capRoot hσ B (fun _ => []) f =
      (λ_ X).hom ≫ f ≫ η (tensor T.Obj) ▷ Y ≫ (λ_ Y).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [show emptyBundle (T := T) pt (w := fun _ => []) rfl = (λ_ (𝟙_ T.Obj)).inv from
    Category.comp_id _]
  exact cap_empty_words f

/-- The second cup of a zigzag of two opposite points. -/
theorem cup_opposite_straighten (p : M × Bool) (hp : opposite (opposite p) = p) :
    (ρ_ (pointObj T p)).inv ≫ pointObj T p ◁ cup (opposite p) ≫ (α_ _ _ _).inv ≫
        adjointHom (cup p) ▷ _ ≫ (λ_ _).hom =
      eqToHom (congrArg (pointObj T) hp.symm) := by
  obtain ⟨s, _ | _⟩ := p
  · change (ρ_ (simpleObj T (T.dual s))).inv ≫ simpleObj T (T.dual s) ◁ labelCoevaluation s ≫
      (α_ _ _ _).inv ≫ adjointHom (adjointHom (labelEvaluation s)) ▷ _ ≫ (λ_ _).hom = 𝟙 _
    rw [adjointHom_adjointHom, reassoc_of% (label_coevaluation_evaluation (T := T) s)]
    simp
  · change (ρ_ (simpleObj T s)).inv ≫ simpleObj T s ◁ adjointHom (labelEvaluation s) ≫
      (α_ _ _ _).inv ≫ adjointHom (labelCoevaluation s) ▷ _ ≫ (λ_ _).hom = 𝟙 _
    simpa using slide_create_annihilate (T := T) s (𝟙 (simpleObj T s))

variable [DecidableEq α]

/-- The sheet of an end whose partner is the only point of the word. -/
theorem openSheet_single [BraidedCategory T.Obj] {z x : α} (hzx : τ z = x) {R V : T.Obj}
    (a : pointsObj T pt [x] ≅ R ⊗ V) :
    openSheet hτ z [x] a =
      cupAt hτ z ≫ pointObj T (pt z) ◁
          (eqToHom (congrArg (fun a => pointObj T (pt a)) hzx) ≫ (ρ_ _).inv ≫ a.hom) ≫
        (α_ _ R V).inv ≫ (β_ (pointObj T (pt z)) R).hom ▷ V ≫ (α_ R _ V).hom := by
  subst hzx
  have h₁ : [τ z].filter (fun y => decide (y ≠ τ z)) = [] := by simp
  have key : ∀ (l : List α), l = [] →
      openState (cupAt hτ z) (wordCups hτ l) (singlePush T pt (τ z) l [τ z]) a =
      cupAt hτ z ≫ pointObj T (pt z) ◁ ((ρ_ _).inv ≫ a.hom) ≫
        (α_ _ R V).inv ≫ (β_ (pointObj T (pt z)) R).hom ▷ V ≫ (α_ R _ V).hom := by
    rintro _ rfl
    have hp : singlePush T pt (τ z) [] [τ z] = 𝟙 _ := (eq_singlePush (m := 𝟙 _) (by
      have h := IsShuffle.left (obj := fun a => pointObj T (pt a)) (τ z)
        (IsShuffle.nil (obj := fun a => pointObj T (pt a)))
      convert h using 1
      monoidal) (List.nodup_singleton _)).symm
    rw [openState, hp, wordCups_nil]
    simp only [wordObj]
    monoidal
  rw [eqToHom_refl, Category.id_comp]
  exact key _ h₁

/-- The sheet with a pair whose second point is alone on the first leg. -/
theorem openSheet_fst [BraidedCategory T.Obj] (z : α) :
    openSheet hτ z [τ z] (sixIso (fun a => pointObj T (pt a)) [] [] [τ z] [] [] []) =
      (cupAt hτ z ≫ pointObj T (pt z) ◁ (ρ_ _).inv) ≫ (λ_ _).inv ≫
        𝟙_ T.Obj ◁ (pointObj T (pt z) ◁ ((ρ_ (pointObj T (pt (τ z)) ⊗ 𝟙_ T.Obj)).inv ≫
          _ ◁ ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ (λ_ _).inv) ≫ (λ_ _).inv)) := by
  rw [openSheet_single hτ rfl, eqToHom_refl, Category.id_comp]
  simp only [sixIso, appendIso, wordObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    braiding_tensorUnit_right]
  monoidal

/-- The sheet with a pair whose second point is alone on the second leg. -/
theorem openSheet_snd [BraidedCategory T.Obj] (z : α) :
    openSheet hτ z [τ z] (sixIso (fun a => pointObj T (pt a)) [] [] [] [] [τ z] []) =
      (cupAt hτ z ≫ pointObj T (pt z) ◁ (ρ_ _).inv) ≫ (λ_ _).inv ≫
        𝟙_ T.Obj ◁ (pointObj T (pt z) ◁ ((ρ_ (pointObj T (pt (τ z)) ⊗ 𝟙_ T.Obj)).inv ≫
          (λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ _ ◁ (λ_ _).inv))) := by
  rw [openSheet_single hτ rfl, eqToHom_refl, Category.id_comp]
  simp only [sixIso, appendIso, wordObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    braiding_tensorUnit_right]
  monoidal

omit [DecidableEq α] in
/-- The empty sheet. -/
theorem closedSheet_empty :
    closedSheet hτ [] (sixIso (fun a => pointObj T (pt a)) ([] : List α) [] [] [] [] []) =
      (λ_ (𝟙_ T.Obj)).inv ≫ 𝟙_ T.Obj ◁ ((λ_ (𝟙_ T.Obj)).inv ≫ 𝟙_ T.Obj ◁ ((λ_ _).inv ≫
        𝟙_ T.Obj ◁ ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ (λ_ _).inv)))) := by
  rw [closedSheet, wordCups_nil, Category.id_comp]
  simp only [sixIso, appendIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- The sheet with a pair whose second point is alone on the root edge. -/
theorem openSheet_root [BraidedCategory T.Obj] {z x : α} (hzx : τ z = x) :
    openSheet hτ z [x] (sixIso (fun a => pointObj T (pt a)) [x] [] [] [] [] []) =
      (cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom ≫
        (eqToHom (congrArg (fun a => pointObj T (pt a)) hzx) ≫ (ρ_ _).inv) ▷ pointObj T (pt z)) ≫
        (pointObj T (pt x) ⊗ 𝟙_ T.Obj) ◁ ((ρ_ (pointObj T (pt z))).inv ≫
          pointObj T (pt z) ◁ ((λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫
            _ ◁ (λ_ _).inv)))) := by
  subst hzx
  rw [openSheet_single hτ rfl, eqToHom_refl, Category.id_comp, Category.id_comp,
    ← BraidedCategory.braiding_naturality_right]
  simp only [sixIso, appendIso, wordObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- The cups at an entry by a leg: one pair, for either leg the same. -/
theorem exists_entryState {z x : α} {p : M × Bool} (hz : pt z = p) (hzx : τ z = x)
    (hx : pt x = opposite p) (t : Bool) :
    letI := B.braidedCategory
    ∃ m : 𝟙_ (T.Obj × T.Obj) ⟶ endPair T pt z t ⊗ pointsPair T pt (singleWords t x),
      sheetState (σ := σ) hτ B ⟨fun _ => [], singleWords t x, fun _ => [], fun _ => []⟩ z t =
        m ≫ (λ_ (endPair T pt z t ⊗ pointsPair T pt (singleWords t x))).inv ≫
          𝟙_ (T.Obj × T.Obj) ◁ (endPair T pt z t ◁ ((ρ_ (pointsPair T pt (singleWords t x))).inv ≫
            _ ◁ ((λ_ _).inv ≫ 𝟙_ (T.Obj × T.Obj) ◁ (λ_ _).inv) ≫ (λ_ _).inv)) ∧
      sheetState (σ := σ) hτ B ⟨fun _ => [], fun _ => [], singleWords t x, fun _ => []⟩ z t =
        m ≫ (λ_ (endPair T pt z t ⊗ pointsPair T pt (singleWords t x))).inv ≫
          𝟙_ (T.Obj × T.Obj) ◁ (endPair T pt z t ◁ ((ρ_ (pointsPair T pt (singleWords t x))).inv ≫
            (λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ _ ◁ (λ_ _).inv))) ∧
      ∀ X : T.Obj, create m X ≫ split _ _ X ≫ (endIso hz t).hom ▷ _ =
        cupInsert p X ≫ pointObj T p ◁
          (((pointEq hx).inv ≫ (singleBundle T pt x t).hom) ▷ X) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hz hzx
  have hl : ∀ X : T.Obj × T.Obj, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  have hr : ∀ X : T.Obj × T.Obj, (ρ_ X).inv = ((ρ_ X.1).inv, (ρ_ X.2).inv) := fun _ => rfl
  cases t
  · refine ⟨(cupAt hτ z ≫ pointObj T (pt z) ◁ (ρ_ _).inv, (λ_ _).inv), ?_, ?_, fun X => ?_⟩
    · refine Prod.ext (@openSheet_fst _ _ _ T _ _ _ hτ _ (reverseBraiding T.Obj) z)
        ((closedSheet_empty hτ).trans ?_)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · refine Prod.ext (@openSheet_snd _ _ _ T _ _ _ hτ _ (reverseBraiding T.Obj) z)
        ((closedSheet_empty hτ).trans ?_)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · rw [cupInsert, Category.assoc, Category.assoc]
      refine create_split_eq (endIso rfl false) _ ?_ X
      rw [show (endIso (T := T) (pt := pt) (z := z) rfl false).hom = (ρ_ _).hom from
        Category.comp_id _]
      refine (create_pair_bottom (cupAt hτ z)).trans ?_
      rw [cupAt, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      rfl
  · refine ⟨((λ_ _).inv, cupAt hτ z ≫ pointObj T (pt z) ◁ (ρ_ _).inv), ?_, ?_, fun X => ?_⟩
    · refine Prod.ext ((closedSheet_empty hτ).trans ?_) (openSheet_fst hτ z)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · refine Prod.ext ((closedSheet_empty hτ).trans ?_) (openSheet_snd hτ z)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · rw [cupInsert, Category.assoc, Category.assoc]
      refine create_split_eq (endIso rfl true) _ ?_ X
      rw [show (endIso (T := T) (pt := pt) (z := z) rfl true).hom = (λ_ _).hom from
        Category.comp_id _]
      refine (create_pair_top (cupAt hτ z)).trans ?_
      rw [cupAt, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      rfl

omit [DecidableEq α] in
/-- A point put in its bundle passes an object as the point does. -/
theorem half_singleBundle (x : α) (t : Bool) (a : T.Obj) :
    letI := B.braidedCategory
    (singleBundle T pt x t).hom ▷ a ≫ (half (pointsPair T pt (singleWords t x)) a).hom =
      (BraidSlide.crossing t (pointObj T (pt x)) a).hom ≫ a ◁ (singleBundle T pt x t).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  cases t
  · exact half_bottom _ a
  · exact half_top _ a

omit [DecidableEq α] in
/-- An empty bundle is created as an empty word is. -/
theorem emptyBundle_eq :
    letI := B.braidedCategory
    emptyBundle (T := T) pt (w := fun _ => []) rfl = ε (tensor T.Obj) :=
  Category.comp_id _

variable (hτi : Function.Involutive τ) {x x' z : α} {p : M × Bool} (hz : pt z = p) (t : Bool)

/-- The entry of a visit by the first leg. -/
theorem endVertex_entry_fst (hzx : τ z = x) (hx : pt x = opposite p) (a b : T.Obj) :
    (λ_ (a ⊗ b)).hom ≫ cupInsert p a ▷ b ≫ (α_ _ _ _).hom ≫
        pointObj T p ◁ ((((pointEq hx).inv ≫ (singleBundle T pt x t).hom) ▷ a) ⊗ₘ
          ((λ_ b).inv ≫ emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ b ≫ (ρ_ _).inv)) =
      emptyBundle pt (w := fun _ => []) rfl ▷ (a ⊗ b) ≫
        capRoot hσ B (fun _ => []) (endVertex hσ hτ B
          ⟨fun _ => [], singleWords t x, fun _ => [], fun _ => []⟩ hz t a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨m, hm, -, key⟩ := exists_entryState (σ := σ) hτ B hz hzx hx t
  have he : endVertex hσ hτ B ⟨fun _ => [], singleWords t x, fun _ => [], fun _ => []⟩ hz t a b =
      (create m (a ⊗ b) ≫ split _ _ (a ⊗ b) ≫ (endIso hz t).hom ▷ _ ≫ pointObj T p ◁
        ((α_ _ a b).inv ≫ _ ◁ ((λ_ b).inv ≫ ε (tensor T.Obj) ▷ b ≫ (ρ_ _).inv))) ≫
        (λ_ _).inv ≫ ε (tensor T.Obj) ▷ _ := by
    rw [endVertex, hm]
    exact frontVertex_fst (endIso hz t) m a b
  rw [capRoot_empty, he, emptyBundle_eq B]
  simp only [Category.assoc]
  rw [reassoc_of% (key (a ⊗ b))]
  simp only [cupInsert, tensor_η, tensor_ε, tensorHom_def]
  monoidal

/-- The entry of a visit by the second leg. -/
theorem endVertex_entry_snd (hzx : τ z = x) (hx : pt x = opposite p) (a b : T.Obj) :
    letI := B.braidedCategory
    (λ_ (a ⊗ b)).hom ≫
        (((λ_ a).inv ≫ emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ a) ⊗ₘ
          (cupInsert p b ≫ pointObj T p ◁
            (((pointEq hx).inv ≫ (singleBundle T pt x t).hom) ▷ b ≫ (ρ_ _).inv))) ≫
        (BraidSlide.place t (pointObj T p)
          [wordBundle T pt (fun _ => []) ⊗ a, wordBundle T pt (singleWords t x) ⊗ b] 1).inv =
      emptyBundle pt (w := fun _ => []) rfl ▷ (a ⊗ b) ≫
        capRoot hσ B (fun _ => []) (endVertex hσ hτ B
          ⟨fun _ => [], fun _ => [], singleWords t x, fun _ => []⟩ hz t a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨m, -, hm, key⟩ := exists_entryState (σ := σ) hτ B hz hzx hx t
  have he : endVertex hσ hτ B ⟨fun _ => [], fun _ => [], singleWords t x, fun _ => []⟩ hz t a b =
      (create m (a ⊗ b) ≫ split _ _ (a ⊗ b) ≫ (endIso hz t).hom ▷ _ ≫ pointObj T p ◁
        ((α_ _ a b).inv ≫ (half (pointsPair T pt (singleWords t x)) a).hom ▷ b ≫ (α_ a _ b).hom ≫
          (((λ_ a).inv ≫ ε (tensor T.Obj) ▷ a) ⊗ₘ (ρ_ _).inv))) ≫
        (λ_ _).inv ≫ ε (tensor T.Obj) ▷ _ := by
    rw [endVertex, hm]
    exact frontVertex_snd (endIso hz t) m a b
  have hg : ((pointEq (T := T) hx).inv ≫ (singleBundle T pt x t).hom) ▷ a ≫
      (half (pointsPair T pt (singleWords t x)) a).hom =
        (BraidSlide.crossing t (pointObj T (opposite p)) a).hom ≫
          a ◁ ((pointEq hx).inv ≫ (singleBundle T pt x t).hom) := by
    have h₁ := half_singleBundle (T := T) (pt := pt) B x t a
    have h₂ := BraidSlide.crossing_naturality_left t (pointEq (T := T) hx).inv a
    erw [comp_whiskerRight, Category.assoc, h₁, reassoc_of% h₂, MonoidalCategory.whiskerLeft_comp]
    rfl
  rw [capRoot_empty, he, emptyBundle_eq B]
  simp only [Category.assoc]
  rw [reassoc_of% (key (a ⊗ b))]
  have hp := create_pair_pass (b := b) t (cup p)
    ((pointEq hx).inv ≫ (singleBundle T pt x t).hom)
    ((λ_ a).inv ≫ ε (tensor T.Obj) ▷ a) (ρ_ (wordBundle T pt (singleWords t x) ⊗ b)).inv hg
  simp only [cupInsert, BraidSlide.place, Category.assoc] at hp ⊢
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.refl_inv, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  erw [hp]
  simp only [tensor_η, tensor_ε]
  monoidal

omit [DecidableEq α] in
/-- The zigzag of the point of the root edge and the end, the exchanged pair in its place. -/
theorem root_zigzag (hzx : τ z = σ x') (hx' : pt x' = p) :
    ((ρ_ (pointObj T (pt x'))).inv ≫ (ρ_ (pointObj T (pt x'))).inv ▷ 𝟙_ T.Obj ≫
        (pointObj T (pt x') ⊗ 𝟙_ T.Obj) ◁ ((cupAt hτ (τ z) ≫
          pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))) ≫
            (eqToHom (congrArg (fun a => pointObj T (pt a)) hzx) ≫ (ρ_ _).inv) ▷
              pointObj T (pt z)) ≫
        (α_ _ _ _).inv ≫ nestedCap hσ [x'] [] ▷ pointObj T (pt z) ≫ (λ_ _).hom) ≫
      (pointEq hz).hom = (pointEq (T := T) hx').hom := by
  have key : ∀ (p₀ b b' c d e : M × Bool) (h₁ : opposite p₀ = b) (h₂ : b' = b)
      (h₃ : opposite b' = c) (h₄ : c = d) (h₅ : d = e) (hp : p₀ = e),
      ((ρ_ (pointObj T p₀)).inv ≫ pointObj T p₀ ◁ (((cup b' ≫
          pointObj T b' ◁ eqToHom (congrArg (pointObj T) h₃)) ≫
            pointObj T b' ◁ eqToHom (congrArg (pointObj T) h₄)) ≫
              eqToHom (congrArg (pointObj T) h₂) ▷ pointObj T d) ≫
        (α_ _ _ _).inv ≫
          adjointHom (cup p₀ ≫ pointObj T p₀ ◁ eqToHom (congrArg (pointObj T) h₁)) ▷ _ ≫
            (λ_ _).hom) ≫ eqToHom (congrArg (pointObj T) h₅) =
        eqToHom (congrArg (pointObj T) hp) := by
    rintro p₀ _ _ _ _ _ rfl rfl rfl rfl rfl hp
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id]
    exact cup_opposite_straighten p₀ hp.symm
  refine Eq.trans ?_ (key (pt x') (pt (σ x')) (pt (τ z)) _ _ p (hσ x').symm (congrArg pt hzx)
    (hτ (τ z)).symm (congrArg pt (hτi z)) hz hx')
  simp only [nestedCap, capAt, cupAt, pointEq, eqToIso.hom, comp_whiskerRight, wordObj]
  monoidal

/-- The cups at an entry by the root edge, capped against the point that came in. -/
theorem exists_rootState (hzx : τ z = σ x') (hx' : pt x' = p) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z)))) :
    letI := B.braidedCategory
    ∃ m : 𝟙_ (T.Obj × T.Obj) ⟶
        pointsPair T pt (fun top => ((singleWords t x' top).map σ).reverse) ⊗ endPair T pt z t,
      sheetState (σ := σ) hτ B ⟨singleWords t x', fun _ => [], fun _ => [], fun _ => []⟩ z t =
        m ≫ pointsPair T pt (fun top => ((singleWords t x' top).map σ).reverse) ◁
          ((ρ_ (endPair T pt z t)).inv ≫ endPair T pt z t ◁ ((λ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫
            _ ◁ ((λ_ _).inv ≫ _ ◁ (λ_ _).inv)))) ∧
      ((ρ_ (pointObj T (pt x'))).inv ≫ (singleBundle T pt x' t).hom ▷ 𝟙_ T.Obj ≫
          wordBundle T pt (singleWords t x') ◁
            (ε (tensor T.Obj) ≫ (tensor T.Obj).map m ≫ δ (tensor T.Obj) _ _) ≫
          (α_ _ _ _).inv ≫ bundleCap hσ B (singleWords t x') ▷ _ ≫ (λ_ _).hom) ≫
        (endIso hz t).hom = c • (pointEq (T := T) hx').hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hl : ∀ X : T.Obj × T.Obj, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  have hr : ∀ X : T.Obj × T.Obj, (ρ_ X).inv = ((ρ_ X.1).inv, (ρ_ X.2).inv) := fun _ => rfl
  let n : 𝟙_ T.Obj ⟶ (pointObj T (pt (σ x')) ⊗ 𝟙_ T.Obj) ⊗ pointObj T (pt z) :=
    cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom ≫
      (eqToHom (congrArg (fun a => pointObj T (pt a)) hzx) ≫ (ρ_ _).inv) ▷ pointObj T (pt z)
  have hval : ((ρ_ (pointObj T (pt x'))).inv ≫ (ρ_ (pointObj T (pt x'))).inv ▷ 𝟙_ T.Obj ≫
      (pointObj T (pt x') ⊗ 𝟙_ T.Obj) ◁ n ≫
        (α_ _ _ _).inv ≫ nestedCap hσ [x'] [] ▷ pointObj T (pt z) ≫ (λ_ _).hom) ≫
      (pointEq hz).hom = c • (pointEq (T := T) hx').hom := by
    rw [← root_zigzag hσ hτ hτi hz hzx hx']
    simp only [n]
    rw [reassoc_of% hc]
    simp only [Category.assoc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  cases t
  · refine ⟨(n, (λ_ _).inv), ?_, ?_⟩
    · refine Prod.ext (@openSheet_root _ _ _ T _ _ _ hτ _ (reverseBraiding T.Obj) _ _ hzx)
        ((closedSheet_empty hτ).trans ?_)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · refine Eq.trans ?_ hval
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (pointEq hz).hom) (capped_pair_bottom n (nestedCap hσ [x'] [])))
  · refine ⟨((λ_ _).inv, n), ?_, ?_⟩
    · refine Prod.ext ((closedSheet_empty hτ).trans ?_) (openSheet_root hτ hzx)
      simp only [prod_comp, prodMonoidal_whiskerLeft, hl, hr]
      monoidal
    · refine Eq.trans ?_ hval
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (pointEq hz).hom) (capped_pair_top n (nestedCap hσ [x'] [])))

/-- The entry of a visit by the root edge. -/
theorem endVertex_entry_root (hzx : τ z = x) (hxx : σ x' = x) (hx' : pt x' = p) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (a b : T.Obj) :
    c • ((pointEq (T := T) hx').hom ▷ (a ⊗ b) ≫
        pointObj T p ◁ (((λ_ a).inv ≫ emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ a) ⊗ₘ
          ((λ_ b).inv ≫ emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ b ≫ (ρ_ _).inv))) =
      (singleBundle T pt x' t).hom ▷ (a ⊗ b) ≫
        capRoot hσ B (singleWords t x') (endVertex hσ hτ B
          ⟨singleWords t x', fun _ => [], fun _ => [], fun _ => []⟩ hz t a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hxx
  obtain ⟨m, hm, hv⟩ := exists_rootState hσ hτ B hτi hz t hzx hx' hc
  have he : endVertex hσ hτ B ⟨singleWords t x', fun _ => [], fun _ => [], fun _ => []⟩ hz t a b =
      create m (a ⊗ b) ≫ split _ _ (a ⊗ b) ≫ _ ◁ ((endIso hz t).hom ▷ _ ≫ pointObj T p ◁
        (((λ_ a).inv ≫ ε (tensor T.Obj) ▷ a) ⊗ₘ
          ((λ_ b).inv ≫ ε (tensor T.Obj) ▷ b ≫ (ρ_ _).inv))) := by
    rw [endVertex, hm]
    exact frontVertex_root (endIso hz t) m a b
  rw [capRoot, he, emptyBundle_eq B]
  rw [← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight, ← hv, comp_whiskerRight,
    Category.assoc]
  refine ((capped_create _ _ _ _).symm.trans ?_)
  simp only [create, split, comp_whiskerRight, Category.assoc]
  rfl

end LatticeConjectures.Modular
