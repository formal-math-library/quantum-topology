import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Full functors that are localisations

A full functor that is surjective on objects and inverts all morphisms is the localisation at all
morphisms when the morphisms that it identifies are identified by each functor to a groupoid
(`CategoryTheory.Functor.isLocalization_top`).
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A full functor that is surjective on objects and inverts all morphisms is a localisation when it
identifies only morphisms that are identified in every groupoid. -/
theorem isLocalization_top (L : C ⥤ D) [L.Full] (hL : ∀ {X Y : C} (f : X ⟶ Y), IsIso (L.map f))
    (hs : Function.Surjective L.obj) (h : ∀ {X Y : C} {f g : X ⟶ Y}, L.map f = L.map g →
      ∀ (H : Type u₁) [Groupoid.{max u₁ v₁} H] (G : C ⥤ H), G.map f = G.map g) :
    L.IsLocalization ⊤ := by
  let Q := (⊤ : MorphismProperty C).Q
  have hQ {X Y : C} (f : X ⟶ Y) : IsIso (Q.map f) := MorphismProperty.Q_inverts ⊤ f trivial
  have hi : MorphismProperty.isomorphisms (⊤ : MorphismProperty C).Localization = ⊤ :=
    Localization.Construction.morphismProperty_eq_top _ (fun _ _ f => hQ f)
      fun _ _ w hw => (Localization.Construction.wIso w hw).symm.isIso_hom
  have hI {X Y : (⊤ : MorphismProperty C).Localization} (f : X ⟶ Y) : IsIso f := by
    have : MorphismProperty.isomorphisms _ f := hi ▸ trivial
    exact this
  let _ : Groupoid (⊤ : MorphismProperty C).Localization := .ofIsIso fun f => hI f
  have hh {X Y : C} {f g : X ⟶ Y} (hf : L.map f = L.map g) : Q.map f = Q.map g := h hf _ Q
  let P : MorphismProperty (⊤ : MorphismProperty C).Localization :=
    fun A B f => ∃ g : A.as.obj ⟶ B.as.obj, Q.map g = f
  have : P.IsStableUnderComposition := ⟨fun _ _ ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨f ≫ g, (Q.map_comp f g).trans (congrArg₂ (· ≫ ·) hf hg)⟩⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P (fun _ _ f => ⟨f, rfl⟩)
      fun X Y w hw => ?_
    have := hL w
    obtain ⟨g, hg⟩ := L.map_surjective (CategoryTheory.inv (L.map w))
    have e : Q.map w ≫ Q.map g = 𝟙 _ := (Q.map_comp w g).symm.trans <|
      (hh (by rw [L.map_comp, hg, IsIso.hom_inv_id, L.map_id])).trans (Q.map_id X)
    exact ⟨g, ((Localization.Construction.wIso w hw).eq_inv_comp.2 e).trans (Category.comp_id _)⟩
  have hP' {A B : (⊤ : MorphismProperty C).Localization} (f : A ⟶ B) : P f := hP ▸ trivial
  have hinv : (⊤ : MorphismProperty C).IsInvertedBy L := fun _ _ f _ => hL f
  let R := Localization.Construction.lift L hinv
  have hR {X Y : C} (f : X ⟶ Y) : R.map (Q.map f) = L.map f := by
    refine (Functor.congr_hom (Localization.Construction.fac L hinv) f).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨hinv, { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨fun Y => ?_⟩ }⟩
  · intro A B f f' hf
    obtain ⟨g, rfl⟩ := hP' f
    obtain ⟨g', rfl⟩ := hP' f'
    exact hh ((hR g).symm.trans (hf.trans (hR g')))
  · intro A B f
    obtain ⟨g, hg⟩ := L.map_surjective (X := A.as.obj) (Y := B.as.obj) f
    exact ⟨Q.map g, (hR g).trans hg⟩
  · obtain ⟨X, rfl⟩ := hs Y
    exact ⟨Q.obj X, ⟨Iso.refl _⟩⟩

/-- Morphisms with the same image in one localisation have the same image in each other one. -/
theorem map_eq_of_isLocalization {D' : Type*} [Category* D'] (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W] (L' : C ⥤ D') [L'.IsLocalization W] {X Y : C} {f g : X ⟶ Y}
    (h : L.map f = L.map g) : L'.map f = L'.map g := by
  let e := Localization.compUniqFunctor L L' W
  rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g, comp_map, comp_map, h]

end CategoryTheory.Functor
