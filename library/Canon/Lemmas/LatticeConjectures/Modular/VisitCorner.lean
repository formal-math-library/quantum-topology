/-
A string that changes its sheet at a corner as a capped pair.
-/
import Canon.Lemmas.CategoryTheory.BraidSlidePair
import Canon.Lemmas.LatticeConjectures.Modular.MarkedVertex

/-!
# A change of sheet as a capped pair

A string in front of some objects goes to a gap in one sheet and comes back in the other: it
winds round the objects before the gap. The same is a pair created out of the string, one point
in each sheet, capped at the gap. When the point in the bottom sheet is the one where the string
arrives, the cap is the annihilation with a crossing before it.

## Main results

* `LatticeConjectures.Modular.corner_topBottom`, `LatticeConjectures.Modular.corner_bottomTop`:
  the pairs round one object.
* `LatticeConjectures.Modular.place_comp_place_inv`: the pairs at the three gaps.
-/

open CategoryTheory MonoidalCategory BraidSlide Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace LatticeConjectures.Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {S S' : C} (η : 𝟙_ C ⟶ S ⊗ S') (ev : S' ⊗ S ⟶ 𝟙_ C)

variable (hz : η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ev = (λ_ S).hom ≫ (ρ_ S).inv)
include hz

/-- From the top sheet to the bottom one: the arriving point is above, the cap is the
annihilation. -/
theorem corner_topBottom (x : C) :
    (λ_ S).inv ▷ x ≫
        (tensor C).map (X := ((𝟙_ C, S) : C × C)) (Y := (S, 𝟙_ C) ⊗ (S', S))
          (η, (λ_ S).inv) ▷ x ≫
        split (S, 𝟙_ C) (S', S) x ≫
        (tensor C).obj (S, 𝟙_ C) ◁ capBehind (k := (S', S)) ev x ≫ (ρ_ S).hom ▷ x =
      (BraidSlide.crossing true S x).hom ≫ (BraidSlide.crossing false S x).inv := by
  have slide : (λ_ x).inv ≫ η ▷ x ≫ (α_ _ _ _).hom ≫ S ◁ (β_ x S').inv =
      (ρ_ x).inv ≫ x ◁ η ≫ (α_ _ _ _).inv ≫ (β_ x S).hom ▷ S' ≫ (α_ _ _ _).hom := by
    have h := BraidedCategory.braiding_naturality_right x η
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    rw [← cancel_mono (S ◁ (β_ x S').hom)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← cancel_mono (α_ S S' x).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h ⊢
    simp only [h, Iso.inv_hom_id_assoc]
  rw [split, capBehind, half, tensor_δ]
  change (λ_ S).inv ▷ x ≫ (η ⊗ₘ (λ_ S).inv) ▷ x ≫
      (tensorδ S (𝟙_ C) S' S ▷ x ≫ (α_ (S ⊗ 𝟙_ C) (S' ⊗ S) x).hom) ≫
      (S ⊗ 𝟙_ C) ◁ (((α_ S' S x).hom ≫ S' ◁ (β_ S x).hom ≫ (α_ S' x S).inv ≫
        (β_ x S').inv ▷ S ≫ (α_ x S' S).hom) ≫ x ◁ ev ≫ (ρ_ x).hom) ≫ (ρ_ S).hom ▷ x =
      (β_ S x).hom ≫ (β_ x S).hom
  rw [tensorδ, braiding_inv_tensorUnit_left]
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ (S ⊗ x) ≫ (S ⊗ S') ◁ (β_ S x).hom) ⊗≫
          S ◁ (β_ x S').inv ▷ S ⊗≫ (S ⊗ x) ◁ ev ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ S x).hom ⊗≫
          ((λ_ x).inv ≫ η ▷ x ≫ (α_ _ _ _).hom ≫ S ◁ (β_ x S').inv) ▷ S ⊗≫
          (S ⊗ x) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ S x).hom ⊗≫ x ◁ η ▷ S ⊗≫
          ((β_ x S).hom ▷ (S' ⊗ S) ≫ (S ⊗ x) ◁ ev) ⊗≫ 𝟙 _ := by
      rw [slide]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ S x).hom ⊗≫ x ◁ (η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ev) ⊗≫
          (β_ x S).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz]; monoidal

/-- From the bottom sheet to the top one: the arriving point is below, the cap has a crossing
before it. -/
theorem corner_bottomTop (x : C) :
    (ρ_ S).inv ▷ x ≫
        (tensor C).map (X := ((S, 𝟙_ C) : C × C)) (Y := (𝟙_ C, S) ⊗ (S, S'))
          ((λ_ S).inv, η) ▷ x ≫
        split (𝟙_ C, S) (S, S') x ≫
        (tensor C).obj (𝟙_ C, S) ◁ capBehind (k := (S, S')) ((β_ S' S).inv ≫ ev) x ≫
          (λ_ S).hom ▷ x =
      (BraidSlide.crossing false S x).hom ≫ (BraidSlide.crossing true S x).inv := by
  have swap : (ρ_ S).inv ≫ S ◁ η ≫ (α_ _ _ _).inv ≫ (β_ S S).inv ▷ S' =
      (λ_ S).inv ≫ η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ (β_ S' S).hom ≫ (α_ _ _ _).inv := by
    have h := BraidedCategory.braiding_naturality_left η S
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [← cancel_mono ((β_ S S).hom ▷ S' ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
    rw [h]
    simp
  have yb : (β_ S' S).hom ▷ x ≫ (α_ _ _ _).hom ≫ S ◁ (β_ S' x).hom ≫ (α_ _ _ _).inv ≫
        (β_ x S).inv ▷ S' ≫ (α_ _ _ _).hom ≫ x ◁ (β_ S' S).inv =
      (α_ _ _ _).hom ≫ S' ◁ (β_ x S).inv ≫ (α_ _ _ _).inv ≫ (β_ S' x).hom ▷ S ≫
        (α_ _ _ _).hom := by
    have h := BraidedCategory.braiding_naturality_right S' (β_ x S).inv
    simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc] at h
    rw [← cancel_mono (x ◁ (β_ S' S).hom)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← cancel_mono (α_ x S S').inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    simp
  have slide : (λ_ x).inv ≫ η ▷ x ≫ (α_ _ _ _).hom ≫ S ◁ (β_ S' x).hom =
      (ρ_ x).inv ≫ x ◁ η ≫ (α_ _ _ _).inv ≫ (β_ S x).inv ▷ S' ≫ (α_ _ _ _).hom := by
    have h := BraidedCategory.braiding_naturality_left η x
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [← cancel_mono ((α_ S x S').inv ≫ (β_ S x).hom ▷ S' ≫ (α_ x S S').hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, Category.comp_id]
    rw [h]
    simp
  rw [split, capBehind, half, tensor_δ]
  change (ρ_ S).inv ▷ x ≫ ((λ_ S).inv ⊗ₘ η) ▷ x ≫
      (tensorδ (𝟙_ C) S S S' ▷ x ≫ (α_ (𝟙_ C ⊗ S) (S ⊗ S') x).hom) ≫
      (𝟙_ C ⊗ S) ◁ (((α_ S S' x).hom ≫ S ◁ (β_ S' x).hom ≫ (α_ S x S').inv ≫
        (β_ x S).inv ▷ S' ≫ (α_ x S S').hom) ≫ x ◁ ((β_ S' S).inv ≫ ev) ≫ (ρ_ x).hom) ≫
          (λ_ S).hom ▷ x =
      (β_ x S).inv ≫ (β_ S x).inv
  rw [tensorδ]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ S).inv ≫ S ◁ η ≫ (α_ _ _ _).inv ≫ (β_ S S).inv ▷ S') ▷ x ⊗≫
          S ◁ S ◁ (β_ S' x).hom ⊗≫ S ◁ (β_ x S).inv ▷ S' ⊗≫
            (S ⊗ x) ◁ ((β_ S' S).inv ≫ ev) ⊗≫ 𝟙 _ := by
      simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (S ⊗ x) ⊗≫ S ◁ ((β_ S' S).hom ▷ x ≫ (α_ _ _ _).hom ≫
          S ◁ (β_ S' x).hom ≫ (α_ _ _ _).inv ≫ (β_ x S).inv ▷ S' ≫ (α_ _ _ _).hom ≫
            x ◁ (β_ S' S).inv) ⊗≫ (S ⊗ x) ◁ ev ⊗≫ 𝟙 _ := by
      rw [swap]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ (S ⊗ x) ≫ (S ⊗ S') ◁ (β_ x S).inv) ⊗≫
          S ◁ (β_ S' x).hom ▷ S ⊗≫ (S ⊗ x) ◁ ev ⊗≫ 𝟙 _ := by
      rw [yb]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ x S).inv ⊗≫
          ((λ_ x).inv ≫ η ▷ x ≫ (α_ _ _ _).hom ≫ S ◁ (β_ S' x).hom) ▷ S ⊗≫
          (S ⊗ x) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ x S).inv ⊗≫ x ◁ η ▷ S ⊗≫
          ((β_ S x).inv ▷ (S' ⊗ S) ≫ (S ⊗ x) ◁ ev) ⊗≫ 𝟙 _ := by
      rw [slide]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ x S).inv ⊗≫ x ◁ (η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ev) ⊗≫
          (β_ S x).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz]; monoidal

omit hz η ev in
variable {q q' k : C × C} in
/-- **A change of sheet at the three gaps.** A pair that changes the sheet round each object does
so at each gap between two letters. -/
theorem place_comp_place_inv (ι : q ⟶ q' ⊗ k) (κ : (tensor C).obj k ⟶ 𝟙_ C)
    (e : (tensor C).obj q ≅ S) (e' : (tensor C).obj q' ≅ S) {o o' : Bool}
    (h : ∀ x : C, e.inv ▷ x ≫ (tensor C).map ι ▷ x ≫ split q' k x ≫
        (tensor C).obj q' ◁ capBehind κ x ≫ e'.hom ▷ x =
      (BraidSlide.crossing o S x).hom ≫ (BraidSlide.crossing o' S x).inv)
    (A X : C) {g : ℕ} (hg : g ≤ 2) :
    e.inv ▷ (A ⊗ (X ⊗ 𝟙_ C)) ≫ (tensor C).map ι ▷ _ ≫ split q' k _ ≫
        (tensor C).obj q' ◁ capGap κ g A (X ⊗ 𝟙_ C) ≫ e'.hom ▷ _ =
      (place o S [A, X] g).hom ≫ (place o' S [A, X] g).inv := by
  match g, hg with
  | 0, _ =>
    have unit : capBehind κ (𝟙_ C) = (ρ_ ((tensor C).obj k)).hom ≫ κ := by
      rw [capBehind, half_unit]; monoidal
    have h1 := h (𝟙_ C)
    have hc : ∀ o : Bool, (BraidSlide.crossing o S (𝟙_ C)).hom = (ρ_ S).hom ≫ (λ_ S).inv :=
      fun o => by cases o <;> simp [BraidSlide.crossing]
    have hi : (BraidSlide.crossing o' S (𝟙_ C)).inv = (λ_ S).hom ≫ (ρ_ S).inv := by
      cases o' <;> simp [BraidSlide.crossing]
    rw [unit, hc, hi] at h1
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id] at h1
    change e.inv ▷ (A ⊗ (X ⊗ 𝟙_ C)) ≫ (tensor C).map ι ▷ _ ≫ split q' k _ ≫
        (tensor C).obj q' ◁ (κ ▷ _ ≫ (λ_ _).hom) ≫ e'.hom ▷ _ = 𝟙 _ ≫ 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ (e.inv ▷ 𝟙_ C ≫ (tensor C).map ι ▷ 𝟙_ C ≫ split q' k (𝟙_ C) ≫
            (tensor C).obj q' ◁ ((ρ_ _).hom ≫ κ) ≫ e'.hom ▷ 𝟙_ C) ▷
              (A ⊗ (X ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [split, split]; monoidal
      _ = _ := by rw [h1]; monoidal
  | 1, _ =>
    change e.inv ▷ (A ⊗ (X ⊗ 𝟙_ C)) ≫ (tensor C).map ι ▷ _ ≫ split q' k _ ≫
        (tensor C).obj q' ◁ ((α_ _ A _).inv ≫ capBehind κ A ▷ (X ⊗ 𝟙_ C)) ≫ e'.hom ▷ _ =
      ((BraidSlide.pass o S A (X ⊗ 𝟙_ C)).hom ≫ A ◁ 𝟙 _) ≫
        A ◁ 𝟙 _ ≫ (BraidSlide.pass o' S A (X ⊗ 𝟙_ C)).inv
    calc
      _ = 𝟙 _ ⊗≫ (e.inv ▷ A ≫ (tensor C).map ι ▷ A ≫ split q' k A ≫
            (tensor C).obj q' ◁ capBehind κ A ≫ e'.hom ▷ A) ▷ (X ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [split, split]; monoidal
      _ = _ := by
        rw [h A]
        simp only [BraidSlide.pass, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_hom, whiskerRightIso_inv]
        monoidal
  | 2, _ =>
    have hp : ∀ o : Bool, (place o S [A, X] 2).hom = S ◁ A ◁ (ρ_ X).hom ≫
        (BraidSlide.crossing o S (A ⊗ X)).hom ≫ (α_ A X S).hom ≫
          A ◁ X ◁ (ρ_ S).inv := fun o => by
      change (BraidSlide.pass o S A (X ⊗ 𝟙_ C)).hom ≫
          A ◁ ((BraidSlide.pass o S X (𝟙_ C)).hom ≫ X ◁ 𝟙 (S ⊗ 𝟙_ C)) = _
      simp only [BraidSlide.pass, crossing_tensor_right, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      monoidal
    have hi : (place o' S [A, X] 2).inv = A ◁ X ◁ (ρ_ S).hom ≫ (α_ A X S).inv ≫
        (BraidSlide.crossing o' S (A ⊗ X)).inv ≫ S ◁ A ◁ (ρ_ X).inv := by
      rw [← cancel_epi (place o' S [A, X] 2).hom, Iso.hom_inv_id, hp o']
      simp
    have nat : ∀ {y z : C} (f : y ⟶ z), S ◁ f ≫ e.inv ▷ z ≫ (tensor C).map ι ▷ z ≫
        split q' k z ≫ (tensor C).obj q' ◁ capBehind κ z ≫ e'.hom ▷ z =
        (e.inv ▷ y ≫ (tensor C).map ι ▷ y ≫ split q' k y ≫
          (tensor C).obj q' ◁ capBehind κ y ≫ e'.hom ▷ y) ≫ S ◁ f := fun {y z} f => by
      rw [whisker_exchange_assoc, whisker_exchange_assoc, split_naturality_assoc,
        ← whiskerLeft_comp_assoc, capBehind_naturality, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, whisker_exchange]
      simp only [Category.assoc]
    rw [hp o, hi]
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp X,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% h (A ⊗ X), reassoc_of% nat, ← MonoidalCategory.whiskerLeft_comp S,
      ← MonoidalCategory.whiskerLeft_comp A, Iso.hom_inv_id]
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl

end LatticeConjectures.Modular
