/-
The category of objects under an object of a bicategory, with lax triangles as arrows.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The homotopy category of the lax coslice of a bicategory

For an object `u` of a bicategory, the objects are the 1-morphisms out of `u`, and an arrow from
`f : u ⟶ x` to `f' : u ⟶ x'` is a pair of `g : x ⟶ x'` and a cell `f ≫ g ⟶ f'`, up to an
invertible cell of `g`.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice`: the category.
* `FusionFieldTheory.BicatCoslice.map`: the functor of a pseudofunctor.
* `FusionFieldTheory.BicatCoslice.isIso_homMk`: an equivalence with an invertible cell is an
  isomorphism; `exists_inverse_of_isIso_homMk`: and conversely.
-/

open CategoryTheory Bicategory

universe w v u w' v' u'

namespace FusionFieldTheory

variable {B : Type u} [Bicategory.{w, v} B] {o : B}

/-- The objects under `o`: the 1-morphisms out of `o`. -/
structure BicatCoslice (o : B) : Type max u v where
  /-- The end of the 1-morphism. -/
  obj : B
  /-- The 1-morphism out of the base. -/
  hom : o ⟶ obj

namespace BicatCoslice

/-- A lax triangle between two objects under `o`. -/
structure Triangle (X Y : BicatCoslice o) : Type max w v where
  /-- The 1-morphism between the ends. -/
  map : X.obj ⟶ Y.obj
  /-- The cell filling the triangle. -/
  cell : X.hom ≫ map ⟶ Y.hom

/-- Two triangles agree when an invertible cell of their 1-morphisms carries one to the other. -/
def Triangle.Rel {X Y : BicatCoslice o} (p q : Triangle X Y) : Prop :=
  ∃ θ : p.map ≅ q.map, X.hom ◁ θ.hom ≫ q.cell = p.cell

/-- An arrow under `o`: a lax triangle up to an invertible cell. -/
def Hom (X Y : BicatCoslice o) : Type max w v :=
  Quot (Triangle.Rel (X := X) (Y := Y))

/-- The composite triangle. -/
abbrev Triangle.comp {X Y Z : BicatCoslice o} (p : Triangle X Y) (q : Triangle Y Z) :
    Triangle X Z :=
  ⟨p.map ≫ q.map, (α_ _ _ _).inv ≫ p.cell ▷ q.map ≫ q.cell⟩

/-- Composites agree when the second triangles do. -/
theorem Triangle.comp_rel_right {X Y Z : BicatCoslice o} (p : Triangle X Y) {q q' : Triangle Y Z}
    (h : q.Rel q') : (p.comp q).Rel (p.comp q') := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨whiskerLeftIso p.map θ, ?_⟩
  simp only [whiskerLeftIso_hom]
  rw [← hθ, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- Composites agree when the first triangles do. -/
theorem Triangle.comp_rel_left {X Y Z : BicatCoslice o} {p p' : Triangle X Y} (q : Triangle Y Z)
    (h : p.Rel p') : (p.comp q).Rel (p'.comp q) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨whiskerRightIso θ q.map, ?_⟩
  simp only [whiskerRightIso_hom]
  rw [← hθ, associator_inv_naturality_middle_assoc, comp_whiskerRight_assoc]

instance : Category.{max w v} (BicatCoslice o) where
  Hom X Y := Hom X Y
  id X := Quot.mk _ ⟨𝟙 X.obj, (ρ_ X.hom).hom⟩
  comp p q := Quot.map₂ Triangle.comp (fun p _ _ h ↦ p.comp_rel_right h)
    (fun _ _ q h ↦ Triangle.comp_rel_left q h) p q
  id_comp := by
    rintro X Y ⟨p⟩
    refine Quot.sound ⟨λ_ p.map, ?_⟩
    simp
  comp_id := by
    rintro X Y ⟨p⟩
    refine Quot.sound ⟨ρ_ p.map, ?_⟩
    simp
  assoc := by
    rintro W X Y Z ⟨p⟩ ⟨q⟩ ⟨r⟩
    refine Quot.sound ⟨α_ p.map q.map r.map, ?_⟩
    simp only [comp_whiskerRight, Category.assoc]
    bicategory

/-- The arrow of a lax triangle. -/
def homMk {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom) : X ⟶ Y :=
  Quot.mk _ ⟨g, a⟩

/-- Every arrow is that of a lax triangle. -/
theorem exists_homMk {X Y : BicatCoslice o} (p : X ⟶ Y) :
    ∃ (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom), p = homMk g a := by
  obtain ⟨⟨g, a⟩⟩ := p
  exact ⟨g, a, rfl⟩

/-- Triangles related by an invertible cell have the same arrow. -/
theorem homMk_eq {X Y : BicatCoslice o} {g g' : X.obj ⟶ Y.obj} {a : X.hom ≫ g ⟶ Y.hom}
    {a' : X.hom ≫ g' ⟶ Y.hom} (θ : g ≅ g') (h : X.hom ◁ θ.hom ≫ a' = a) :
    homMk g a = homMk g' a' :=
  Quot.sound ⟨θ, h⟩

/-- The identity is the triangle of the identity. -/
theorem id_eq_homMk (X : BicatCoslice o) : 𝟙 X = homMk (𝟙 X.obj) (ρ_ X.hom).hom :=
  rfl

/-- The composite of two triangles. -/
theorem homMk_comp {X Y Z : BicatCoslice o} (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom)
    (g' : Y.obj ⟶ Z.obj) (a' : Y.hom ≫ g' ⟶ Z.hom) :
    homMk g a ≫ homMk g' a' = homMk (g ≫ g') ((α_ _ _ _).inv ≫ a ▷ g' ≫ a') :=
  rfl

/-- A triangle with invertible cell and invertible 1-morphism has a right inverse of that kind. -/
theorem exists_comp_eq_id {X Y : BicatCoslice o} {g : X.obj ⟶ Y.obj} (g' : Y.obj ⟶ X.obj)
    (η : g ≫ g' ≅ 𝟙 X.obj) (a : X.hom ≫ g ≅ Y.hom) :
    ∃ b : Y.hom ≫ g' ≅ X.hom, homMk g a.hom ≫ homMk g' b.hom = 𝟙 X := by
  refine ⟨whiskerRightIso a.symm g' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso X.hom η ≪≫ ρ_ X.hom, ?_⟩
  rw [homMk_comp, id_eq_homMk]
  refine homMk_eq η ?_
  simp

/-- A triangle whose 1-morphism is an equivalence and whose cell is invertible is an
isomorphism. -/
theorem isIso_homMk {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj) (g' : Y.obj ⟶ X.obj)
    (η : g ≫ g' ≅ 𝟙 X.obj) (η' : g' ≫ g ≅ 𝟙 Y.obj) (a : X.hom ≫ g ⟶ Y.hom) [IsIso a] :
    IsIso (homMk g a) := by
  obtain ⟨b, hb⟩ := exists_comp_eq_id g' η (asIso a)
  obtain ⟨c, hc⟩ := exists_comp_eq_id g η' b
  refine ⟨homMk g' b.hom, hb, ?_⟩
  have : homMk g c.hom = homMk g a := by
    have := congrArg (homMk g a ≫ ·) hc
    rw [← Category.assoc, ← asIso_hom a, hb, Category.id_comp, Category.comp_id] at this
    exact this
  rw [← this, hc]

/-- **The parts of an isomorphism.** The 1-morphism of a triangle which is an isomorphism has an
inverse up to invertible cells, and its cell is invertible. -/
theorem exists_inverse_of_isIso_homMk {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj)
    (a : X.hom ≫ g ⟶ Y.hom) [IsIso (homMk g a)] :
    IsIso a ∧ ∃ g' : Y.obj ⟶ X.obj, Nonempty (g ≫ g' ≅ 𝟙 X.obj) ∧ Nonempty (g' ≫ g ≅ 𝟙 Y.obj) := by
  obtain ⟨g', b, hb⟩ := exists_homMk (inv (homMk g a))
  -- two triangles with the same arrow are related
  have rel : ∀ {Z Z' : BicatCoslice o} {p q : Triangle Z Z'},
      (Quot.mk Triangle.Rel p : Hom Z Z') = Quot.mk _ q → p.Rel q := by
    intro Z Z' p q h
    refine (Equivalence.quot_mk_eq_iff ?_ p q).1 h
    refine ⟨fun p ↦ ⟨Iso.refl _, by simp⟩, fun {p q} ⟨θ, hθ⟩ ↦ ⟨θ.symm, by simp [← hθ]⟩,
      fun {p q r} ⟨θ, hθ⟩ ⟨θ', hθ'⟩ ↦ ⟨θ ≪≫ θ', ?_⟩⟩
    rw [Iso.trans_hom, whiskerLeft_comp, Category.assoc, hθ', hθ]
  have h₁ := IsIso.hom_inv_id (homMk g a)
  have h₂ := IsIso.inv_hom_id (homMk g a)
  rw [hb, homMk_comp] at h₁ h₂
  obtain ⟨θ, hθ⟩ := rel h₁
  obtain ⟨θ', hθ'⟩ := rel h₂
  dsimp at θ θ' hθ hθ'
  have i₁ : IsIso (a ▷ g' ≫ b) := by
    have : a ▷ g' ≫ b = (α_ X.hom g g').hom ≫ X.hom ◁ θ.hom ≫ (ρ_ X.hom).hom := by
      rw [hθ, Iso.hom_inv_id_assoc]
    rw [this]
    infer_instance
  have i₂ : IsIso (b ▷ g ≫ a) := by
    have : b ▷ g ≫ a = (α_ Y.hom g' g).hom ≫ Y.hom ◁ θ'.hom ≫ (ρ_ Y.hom).hom := by
      rw [hθ', Iso.hom_inv_id_assoc]
    rw [this]
    infer_instance
  -- whiskering by the inverse reflects retractions
  let r : Y.hom ≫ g' ⟶ (X.hom ≫ g) ≫ g' := b ≫ inv (a ▷ g' ≫ b)
  have hr : a ▷ g' ≫ r = 𝟙 _ := by
    simp only [r]
    rw [← Category.assoc, IsIso.hom_inv_id]
  let J : ∀ k : o ⟶ Y.obj, k ≅ (k ≫ g') ≫ g := fun k ↦
    (ρ_ k).symm ≪≫ whiskerLeftIso k θ'.symm ≪≫ (α_ k g' g).symm
  have hg : a = (J _).hom ≫ (a ▷ g') ▷ g ≫ (J _).inv := by
    simp only [J, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
      whiskerLeft_inv_hom_assoc]
    simp
  have : IsSplitMono a := ⟨⟨{
    retraction := (J _).hom ≫ r ▷ g ≫ (J _).inv
    id := by
      conv_lhs => rw [hg]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← comp_whiskerRight_assoc, hr]
      simp }⟩⟩
  have : Epi a := epi_of_epi (b ▷ g) a
  exact ⟨isIso_of_epi_of_isSplitMono a, g', ⟨θ⟩, ⟨θ'⟩⟩

variable {D : Type u'} [Bicategory.{w', v'} D]

/-- The image of a triangle under a pseudofunctor. -/
abbrev Triangle.image (F : Pseudofunctor B D) {X Y : BicatCoslice o} (p : Triangle X Y) :
    Triangle (⟨F.obj X.obj, F.map X.hom⟩ : BicatCoslice (F.obj o))
      ⟨F.obj Y.obj, F.map Y.hom⟩ :=
  ⟨F.map p.map, (F.mapComp X.hom p.map).inv ≫ F.map₂ p.cell⟩

/-- The functor on objects under `o` of a pseudofunctor, with a name for the image of `o`. The
ends of the images of objects are the images of their ends by definition. -/
def map (F : Pseudofunctor B D) {o' : D} (ho : F.obj o = o') :
    BicatCoslice o ⥤ BicatCoslice o' where
  obj X := ⟨F.obj X.obj, ho ▸ F.map X.hom⟩
  map {X Y} := by
    subst ho
    exact Quot.map (Triangle.image F) fun p q ⟨θ, hθ⟩ ↦ ⟨F.map₂Iso θ, by
      change F.map X.hom ◁ F.map₂ θ.hom ≫ (F.mapComp X.hom q.map).inv ≫ F.map₂ q.cell =
        (F.mapComp X.hom p.map).inv ≫ F.map₂ p.cell
      rw [← hθ, PrelaxFunctor.map₂_comp, F.map₂_whisker_left]
      simp⟩
  map_id X := by
    subst ho
    exact Quot.sound ⟨F.mapId X.obj, by simp [F.map₂_right_unitor]⟩
  map_comp := by
    subst ho
    rintro X Y Z ⟨p⟩ ⟨q⟩
    refine Quot.sound ⟨F.mapComp p.map q.map, ?_⟩
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, comp_whiskerRight,
      Category.assoc]
    have h : F.map₂ (α_ X.hom p.map q.map).inv =
        inv (F.map₂ (α_ X.hom p.map q.map).hom) :=
      IsIso.eq_inv_of_hom_inv_id (by rw [← PrelaxFunctor.map₂_comp]; simp)
    simp only [h, F.map₂_associator]
    simp

/-- The image of a triangle. -/
theorem map_homMk (F : Pseudofunctor B D) {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj)
    (a : X.hom ≫ g ⟶ Y.hom) :
    (map F rfl).map (homMk g a) =
      homMk (X := (map F rfl).obj X) (Y := (map F rfl).obj Y) (F.map g)
        ((F.mapComp X.hom g).inv ≫ F.map₂ a) :=
  rfl

end BicatCoslice

end FusionFieldTheory
