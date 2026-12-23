import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Pairing

/-!
# Restricted triangles and universal arrows

An arrow under an object restricts another one when it is given by a cell into the 1-morphism of
the other, followed by the cell of the other.  Restriction is kept by composition and by
pseudofunctors and read in the images under a pair exhibiting products.  An arrow into the
identity of the object is a counit when the identity of its source restricts it
followed by a tight arrow and it restricts itself only along invertible cells.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.IsRestriction`.
* `FusionFieldTheory.BicatCoslice.isStrong_of_isIso`: isomorphisms are strong.
* `FusionFieldTheory.BicatCoslice.cellIso`: the isomorphism of an invertible cell.
* `FusionFieldTheory.BicatCoslice.isRestriction_of_isRestriction_map`: restrictions of pairs.
* `FusionFieldTheory.BicatCoslice.exists_adjunction_of_isRestriction_id`: the criterion.
-/

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

namespace FusionFieldTheory.BicatCoslice

variable {B : Type u} [Bicategory.{w, v} B] {o : B} {X Y Z : BicatCoslice o}

/-- An arrow restricts another when a cell of the 1-morphisms followed by the cell of the other
is its cell. -/
def IsRestriction (r r' : X ⟶ Y) : Prop :=
  ∃ (g g' : X.obj ⟶ Y.obj) (η : g ⟶ g') (a' : X.hom ≫ g' ⟶ Y.hom),
    r = homMk g (X.hom ◁ η ≫ a') ∧ r' = homMk g' a'

/-- A restricted triangle restricts the triangle. -/
theorem isRestriction_homMk {g g' : X.obj ⟶ Y.obj} (η : g ⟶ g') (a' : X.hom ≫ g' ⟶ Y.hom) :
    IsRestriction (homMk g (X.hom ◁ η ≫ a')) (homMk g' a') :=
  ⟨g, g', η, a', rfl, rfl⟩

/-- Every arrow restricts itself. -/
theorem IsRestriction.refl (r : X ⟶ Y) : IsRestriction r r := by
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  exact ⟨g, g, 𝟙 g, a, by simp, rfl⟩

/-- A restriction is a restriction of any triangle of the other arrow. -/
theorem IsRestriction.exists_eq {r : X ⟶ Y} {g' : X.obj ⟶ Y.obj} {a' : X.hom ≫ g' ⟶ Y.hom}
    (h : IsRestriction r (homMk g' a')) :
    ∃ (g : X.obj ⟶ Y.obj) (η : g ⟶ g'), r = homMk g (X.hom ◁ η ≫ a') := by
  obtain ⟨g, g₁, η, a₁, hr, e⟩ := h
  obtain ⟨θ, hθ⟩ := homMk_eq_iff.1 e
  exact ⟨g, η ≫ θ.inv, hr.trans (by rw [← hθ]; simp [← whiskerLeft_comp_assoc])⟩

/-- Restrictions followed by an arrow. -/
theorem IsRestriction.comp_right {r r' : X ⟶ Y} (h : IsRestriction r r') (s : Y ⟶ Z) :
    IsRestriction (r ≫ s) (r' ≫ s) := by
  obtain ⟨g, g', η, a', rfl, rfl⟩ := h
  obtain ⟨k, b, rfl⟩ := exists_homMk s
  rw [homMk_restrict_comp, homMk_comp]
  exact isRestriction_homMk _ _

/-- An arrow followed by restrictions. -/
theorem IsRestriction.comp_left (s : X ⟶ Y) {r r' : Y ⟶ Z} (h : IsRestriction r r') :
    IsRestriction (s ≫ r) (s ≫ r') := by
  obtain ⟨g, g', η, a', rfl, rfl⟩ := h
  obtain ⟨k, b, rfl⟩ := exists_homMk s
  rw [homMk_comp, homMk_comp]
  have e : (α_ X.hom k g).inv ≫ b ▷ g ≫ Y.hom ◁ η ≫ a' =
      X.hom ◁ (k ◁ η) ≫ (α_ X.hom k g').inv ≫ b ▷ g' ≫ a' := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rw [e]
  exact isRestriction_homMk _ _

/-- A restriction of a restriction is a restriction. -/
theorem IsRestriction.trans {r r' r'' : X ⟶ Y} (h : IsRestriction r r')
    (h' : IsRestriction r' r'') : IsRestriction r r'' := by
  obtain ⟨g', g'', η', a'', rfl, rfl⟩ := h'
  obtain ⟨g, η, rfl⟩ := h.exists_eq
  exact ⟨g, g'', η ≫ η', a'', by simp, rfl⟩

/-- Pseudofunctors keep restrictions. -/
theorem IsRestriction.map {D : Type u₁} [Bicategory.{w₁, v₁} D] (F : Pseudofunctor B D) {o' : D}
    (ho : F.obj o = o') {r r' : X ⟶ Y} (h : IsRestriction r r') :
    IsRestriction ((BicatCoslice.map F ho).map r) ((BicatCoslice.map F ho).map r') := by
  subst ho
  obtain ⟨g, g', η, a', rfl, rfl⟩ := h
  rw [map_homMk, map_homMk]
  have e : (F.mapComp X.hom g).inv ≫ F.map₂ (X.hom ◁ η ≫ a') =
      F.map X.hom ◁ F.map₂ η ≫ (F.mapComp X.hom g').inv ≫ F.map₂ a' := by
    simp [F.map₂_whisker_left]
  exact ⟨_, _, F.map₂ η, _, congrArg (homMk _) e, rfl⟩

/-- An arrow out of an object with invertible 1-morphism restricts every tight one. -/
theorem isRestriction_of_isTight (hX : IsInvertible X.hom) (r : X ⟶ Y) {s : X ⟶ Y}
    (hs : IsTight s) : IsRestriction r s := by
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  obtain ⟨k, b, rfl, hb⟩ := hs
  obtain ⟨k', ⟨i⟩, ⟨j⟩⟩ := hX
  let F := (precomposing o X.obj Y.obj).obj X.hom
  have : F.IsEquivalence := (precompEquivalenceOfIso i j Y.obj).isEquivalence_functor
  obtain ⟨η, hη⟩ := F.map_surjective (X := g) (Y := k) (a ≫ @inv _ _ _ _ b hb)
  refine ⟨g, k, η, b, ?_, rfl⟩
  congr 1
  have hη' : X.hom ◁ η = a ≫ @inv _ _ _ _ b hb := hη
  rw [hη', Category.assoc, @IsIso.inv_hom_id _ _ _ _ b hb, Category.comp_id]

/-- Isomorphisms are strong. -/
theorem isStrong_of_isIso (r : X ⟶ Y) [IsIso r] : IsStrong r := by
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  obtain ⟨g', a', hr'⟩ := exists_homMk (inv (homMk g a))
  have h₁ := IsIso.hom_inv_id (homMk g a)
  have h₂ := IsIso.inv_hom_id (homMk g a)
  rw [hr', homMk_comp, id_eq_homMk] at h₁ h₂
  obtain ⟨θ₁, hθ₁⟩ := homMk_eq_iff.1 h₁
  obtain ⟨θ₂, hθ₂⟩ := homMk_eq_iff.1 h₂
  refine ⟨g, a, rfl, ⟨g', ⟨θ₁.symm⟩, ⟨θ₂⟩⟩, ?_⟩
  have h₁' : IsIso (a ▷ g' ≫ a') := by
    have e : a ▷ g' ≫ a' = (α_ X.hom g g').hom ≫ X.hom ◁ θ₁.hom ≫ (ρ_ X.hom).hom := by
      rw [hθ₁, Iso.hom_inv_id_assoc]
    rw [e]
    infer_instance
  have h₂' : IsIso (a' ▷ g ≫ a) := by
    have e : a' ▷ g ≫ a = (α_ Y.hom g' g).hom ≫ Y.hom ◁ θ₂.hom ≫ (ρ_ Y.hom).hom := by
      rw [hθ₂, Iso.hom_inv_id_assoc]
    rw [e]
    infer_instance
  let F := (postcomposing o Y.obj X.obj).obj g'
  have : F.IsEquivalence :=
    (postcompEquivalenceOfIso θ₂.symm θ₁ o).isEquivalence_functor
  have : Mono (a ▷ g') := (SplitMono.mk (a' ≫ inv (a ▷ g' ≫ a')) (by
    rw [← Category.assoc, IsIso.hom_inv_id])).mono
  have : Mono a := ⟨fun g h e ↦ F.map_injective ((cancel_mono (a ▷ g')).1 (by
    change g ▷ g' ≫ a ▷ g' = h ▷ g' ≫ a ▷ g'
    rw [← comp_whiskerRight, e, comp_whiskerRight]))⟩
  have : IsSplitEpi a := ⟨⟨inv (a' ▷ g ≫ a) ≫ a' ▷ g, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  exact isIso_of_mono_of_isSplitEpi a

section Cells

variable {x x' : B} {f f' : o ⟶ x} {g : o ⟶ x'}

/-- An invertible cell between two 1-morphisms gives an isomorphism of objects. -/
def cellIso (κ : f ≅ f') : (⟨x, f⟩ : BicatCoslice o) ≅ ⟨x, f'⟩ where
  hom := homMk (𝟙 x) ((ρ_ f).hom ≫ κ.hom)
  inv := homMk (𝟙 x) ((ρ_ f').hom ≫ κ.inv)
  hom_inv_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_eq (λ_ (𝟙 x)) (by simp [unitors_equal])
  inv_hom_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_eq (λ_ (𝟙 x)) (by simp [unitors_equal])

/-- A triangle after an invertible cell. -/
theorem cellIso_hom_comp (κ : f ≅ f') (θ : x ⟶ x') (c : f' ≫ θ ⟶ g) :
    (cellIso κ).hom ≫ homMk (X := (⟨x, f'⟩ : BicatCoslice o)) (Y := ⟨x', g⟩) θ c =
      homMk (X := (⟨x, f⟩ : BicatCoslice o)) (Y := ⟨x', g⟩) θ (κ.hom ▷ θ ≫ c) := by
  refine (homMk_comp _ _ _ _).trans (homMk_eq (λ_ θ) ?_)
  simp

/-- A triangle before an invertible cell. -/
theorem comp_cellIso_hom {g' : o ⟶ x'} (κ : g ≅ g') (θ : x ⟶ x') (c : f ≫ θ ⟶ g) :
    homMk (X := (⟨x, f⟩ : BicatCoslice o)) (Y := ⟨x', g⟩) θ c ≫ (cellIso κ).hom =
      homMk (X := (⟨x, f⟩ : BicatCoslice o)) (Y := ⟨x', g'⟩) θ (c ≫ κ.hom) := by
  refine (homMk_comp _ _ _ _).trans (homMk_eq (ρ_ θ) ?_)
  simp

end Cells

section Pairing

variable {D₁ : Type u₁} [Bicategory.{w₁, v₁} D₁] {D₂ : Type u₂} [Bicategory.{w₂, v₂} D₂]
  (F₁ : Pseudofunctor B D₁) (F₂ : Pseudofunctor B D₂)
  (hF : ∀ x y : B, (pairMapFunctor F₁ F₂ x y).IsEquivalence)
  {o₁ : D₁} {o₂ : D₂} (ho₁ : F₁.obj o = o₁) (ho₂ : F₂.obj o = o₂)

include hF in
/-- An arrow whose images restrict those of another one restricts it. -/
theorem isRestriction_of_isRestriction_map {r r' : X ⟶ Y}
    (h₁ : IsRestriction ((map F₁ ho₁).map r) ((map F₁ ho₁).map r'))
    (h₂ : IsRestriction ((map F₂ ho₂).map r) ((map F₂ ho₂).map r')) : IsRestriction r r' := by
  subst ho₁ ho₂
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  obtain ⟨g', a', rfl⟩ := exists_homMk r'
  simp only [map_homMk] at h₁ h₂
  obtain ⟨k₁, η₁, e₁⟩ := h₁.exists_eq
  obtain ⟨k₂, η₂, e₂⟩ := h₂.exists_eq
  obtain ⟨θ₁, hθ₁⟩ := homMk_eq_iff.1 e₁
  obtain ⟨θ₂, hθ₂⟩ := homMk_eq_iff.1 e₂
  have := hF X.obj Y.obj
  obtain ⟨η, hη⟩ := (pairMapFunctor F₁ F₂ X.obj Y.obj).map_surjective (X := g) (Y := g')
    (θ₁.hom ≫ η₁, θ₂.hom ≫ η₂)
  refine ⟨g, g', η, a', congrArg (homMk g) ?_, rfl⟩
  have := hF o Y.obj
  refine (pairMapFunctor F₁ F₂ o Y.obj).map_injective (Prod.ext ?_ ?_)
  · refine ((cancel_epi (F₁.mapComp X.hom g).inv).1 ?_).symm
    show _ ≫ F₁.map₂ (X.hom ◁ η ≫ a') = _
    rw [PrelaxFunctor.map₂_comp, F₁.map₂_whisker_left,
      show F₁.map₂ η = θ₁.hom ≫ η₁ from congrArg Prod.fst hη]
    have h' : F₁.map X.hom ◁ θ₁.hom ≫ F₁.map X.hom ◁ η₁ ≫ (F₁.mapComp X.hom g').inv ≫
        F₁.map₂ a' = (F₁.mapComp X.hom g).inv ≫ F₁.map₂ a := hθ₁
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (· ≫ _) (whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans h')
  · refine ((cancel_epi (F₂.mapComp X.hom g).inv).1 ?_).symm
    show _ ≫ F₂.map₂ (X.hom ◁ η ≫ a') = _
    rw [PrelaxFunctor.map₂_comp, F₂.map₂_whisker_left,
      show F₂.map₂ η = θ₂.hom ≫ η₂ from congrArg Prod.snd hη]
    have h' : F₂.map X.hom ◁ θ₂.hom ≫ F₂.map X.hom ◁ η₂ ≫ (F₂.mapComp X.hom g').inv ≫
        F₂.map₂ a' = (F₂.mapComp X.hom g).inv ≫ F₂.map₂ a := hθ₂
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (· ≫ _) (whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans h')

end Pairing

section Universal

variable {l : X.obj ⟶ o} {a : X.hom ≫ l ⟶ 𝟙 o}

/-- When the identity restricts a triangle into the identity of the base followed by a tight
arrow, and the triangle restricts itself only along invertible cells, it is a counit. -/
theorem exists_adjunction_of_isRestriction_id {s : (⟨o, 𝟙 o⟩ : BicatCoslice o) ⟶ X}
    (hs : IsTight s)
    (hσ : IsRestriction (𝟙 X) (homMk (Y := (⟨o, 𝟙 o⟩ : BicatCoslice o)) l a ≫ s))
    (hinj : ∀ η : l ⟶ l, X.hom ◁ η ≫ a = a → IsIso η) :
    ∃ adj : Adjunction l X.hom, adj.counit = a := by
  obtain ⟨m, b, rfl, _⟩ := hs
  let j : m ≅ X.hom := (λ_ m).symm ≪≫ asIso b
  have hs' : homMk (X := (⟨o, 𝟙 o⟩ : BicatCoslice o)) m b = homMk X.hom (λ_ X.hom).hom := by
    refine homMk_eq j ?_
    change 𝟙 o ◁ j.hom ≫ (λ_ X.hom).hom = b
    simp [j]
  rw [hs', homMk_comp] at hσ
  obtain ⟨g, η, e⟩ := hσ.exists_eq
  rw [id_eq_homMk] at e
  obtain ⟨θ, hθ⟩ := homMk_eq_iff.1 e
  let σ : 𝟙 X.obj ⟶ l ≫ X.hom := θ.hom ≫ η
  have hσ' : X.hom ◁ σ ≫ (α_ X.hom l X.hom).inv ≫ a ▷ X.hom ≫ (λ_ X.hom).hom =
      (ρ_ X.hom).hom := by
    simpa [σ] using hθ
  -- the value on a cell determines it up to the other zigzag
  let back {n : X.obj ⟶ o} (c : X.hom ≫ n ⟶ 𝟙 o) : n ⟶ l :=
    (λ_ n).inv ≫ σ ▷ n ≫ (α_ l X.hom n).hom ≫ l ◁ c ≫ (ρ_ l).hom
  have hback : ∀ {n : X.obj ⟶ o} (τ : n ⟶ l), back (X.hom ◁ τ ≫ a) = τ ≫ back a := by
    intro n τ
    simp only [back, whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    simp
  have hfix : X.hom ◁ back a ≫ a = a := by
    calc X.hom ◁ back a ≫ a
        = 𝟙 _ ⊗≫ X.hom ◁ σ ▷ l ⊗≫ ((X.hom ≫ l) ◁ a ≫ a ▷ 𝟙 o) ⊗≫ 𝟙 _ := by
          simp only [back]; bicategory
      _ = 𝟙 _ ⊗≫ (X.hom ◁ σ ≫ (α_ X.hom l X.hom).inv ≫ a ▷ X.hom ≫ (λ_ X.hom).hom) ▷ l ⊗≫
            a ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = a := by rw [hσ']; bicategory
  have hid : back a = 𝟙 l := by
    have := hinj _ hfix
    have h := hback (back a)
    rw [hfix] at h
    exact (cancel_epi (back a)).1 (by rw [← h, Category.comp_id])
  refine ⟨{ unit := σ, counit := a, left_triangle := ?_, right_triangle := ?_ }, rfl⟩
  · have h : leftZigzag σ a = (λ_ l).hom ≫ back a ≫ (ρ_ l).inv := by
      simp only [leftZigzag, back]; bicategory
    simp [h, hid]
  · have h : rightZigzag σ a = X.hom ◁ σ ≫ (α_ X.hom l X.hom).inv ≫ a ▷ X.hom := by
      simp only [rightZigzag]; bicategory
    rw [h, ← hσ']
    simp

end Universal

end FusionFieldTheory.BicatCoslice
