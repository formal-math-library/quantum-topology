import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.CosliceCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Tight and universal triangles under an object

An arrow under `o` is tight when its cell is invertible; tight arrows out of an object whose
1-morphism from `o` is invertible are unique.  An arrow is universal when cells into its
1-morphism are the cells filling triangles over it; counits give such arrows, also after a
tight arrow out of the identity of `o`.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.IsTight`, `tight_eq_of_isInvertible`.
* `FusionFieldTheory.BicatCoslice.IsUniversal`, `isUniversal_homMk`.
* `FusionFieldTheory.BicatCoslice.homMk_restrict_comp`: composites with restricted triangles.
-/

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

universe w v u w' v' u'

namespace FusionFieldTheory.BicatCoslice

variable {B : Type u} [Bicategory.{w, v} B] {o : B} {X Y Z : BicatCoslice o}

/-- Two triangles have one arrow exactly when an invertible cell carries one to the other. -/
theorem homMk_eq_iff {g g' : X.obj ⟶ Y.obj} {a : X.hom ≫ g ⟶ Y.hom} {a' : X.hom ≫ g' ⟶ Y.hom} :
    homMk g a = homMk g' a' ↔ ∃ θ : g ≅ g', X.hom ◁ θ.hom ≫ a' = a := by
  refine ⟨fun h ↦ ?_, fun ⟨θ, hθ⟩ ↦ homMk_eq θ hθ⟩
  have heq : Equivalence (Triangle.Rel (X := X) (Y := Y)) :=
    ⟨fun p ↦ ⟨Iso.refl _, by simp⟩,
      fun {p q} ⟨θ, hθ⟩ ↦ ⟨θ.symm, by rw [← hθ, ← Category.assoc]; simp⟩,
      fun {p q r} ⟨θ, hθ⟩ ⟨θ', hθ'⟩ ↦ ⟨θ ≪≫ θ', by
        rw [← hθ, ← hθ', Iso.trans_hom, whiskerLeft_comp, Category.assoc]⟩⟩
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The triangle with smaller 1-morphism composed with a triangle is the composite with smaller
1-morphism. -/
theorem homMk_restrict_comp {g g' : X.obj ⟶ Y.obj} (θ : g' ⟶ g) (a : X.hom ≫ g ⟶ Y.hom)
    (h : Y.obj ⟶ Z.obj) (b : Y.hom ≫ h ⟶ Z.hom) :
    homMk g' (X.hom ◁ θ ≫ a) ≫ homMk h b =
      homMk (g' ≫ h) (X.hom ◁ (θ ▷ h) ≫ (α_ _ _ _).inv ≫ a ▷ h ≫ b) := by
  rw [homMk_comp]
  congr 1
  rw [comp_whiskerRight_assoc, associator_inv_naturality_middle_assoc]

/-- An arrow is tight when its cell is invertible. -/
def IsTight (r : X ⟶ Y) : Prop :=
  ∃ (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom), r = homMk g a ∧ IsIso a

/-- The cells of a tight arrow are invertible. -/
theorem IsTight.isIso {g : X.obj ⟶ Y.obj} {a : X.hom ≫ g ⟶ Y.hom} (h : IsTight (homMk g a)) :
    IsIso a := by
  obtain ⟨g', a', e, h'⟩ := h
  obtain ⟨θ, hθ⟩ := homMk_eq_iff.1 e
  rw [← hθ]
  infer_instance

/-- A triangle with invertible cell gives a tight arrow. -/
theorem isTight_homMk (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom) [IsIso a] :
    IsTight (homMk g a) :=
  ⟨g, a, rfl, inferInstance⟩

/-- Identities are tight. -/
theorem isTight_id (X : BicatCoslice o) : IsTight (𝟙 X) :=
  ⟨_, _, id_eq_homMk X, inferInstance⟩

/-- Arrows between equal objects are tight. -/
theorem isTight_eqToHom (h : X = Y) : IsTight (eqToHom h) := by
  subst h
  exact isTight_id X

/-- Composites of tight arrows are tight. -/
theorem IsTight.comp {r : X ⟶ Y} {s : Y ⟶ Z} (hr : IsTight r) (hs : IsTight s) :
    IsTight (r ≫ s) := by
  obtain ⟨g, a, rfl, _⟩ := hr
  obtain ⟨h, b, rfl, _⟩ := hs
  exact ⟨_, _, homMk_comp g a h b, inferInstance⟩

/-- Pseudofunctors keep tight arrows. -/
theorem IsTight.map {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor B D) {o' : D}
    (ho : F.obj o = o') {r : X ⟶ Y} (hr : IsTight r) :
    IsTight ((BicatCoslice.map F ho).map r) := by
  subst ho
  obtain ⟨g, a, rfl, _⟩ := hr
  rw [map_homMk]
  exact @isTight_homMk _ _ _ ((BicatCoslice.map F rfl).obj X) ((BicatCoslice.map F rfl).obj Y) _ _
    (inferInstanceAs (IsIso ((F.mapComp X.hom g).inv ≫ F.map₂ a)))

/-- There is one tight arrow out of an object whose 1-morphism is invertible to each object. -/
theorem tight_eq_of_isInvertible (hX : IsInvertible X.hom) {r s : X ⟶ Y} (hr : IsTight r)
    (hs : IsTight s) : r = s := by
  obtain ⟨g, a, rfl, _⟩ := hr
  obtain ⟨h, b, rfl, _⟩ := hs
  obtain ⟨k, ⟨i⟩, ⟨j⟩⟩ := hX
  have := (precompEquivalenceOfIso i j Y.obj).isEquivalence_functor
  let F := (Bicategory.precomposing o X.obj Y.obj).obj X.hom
  have : F.IsEquivalence := this
  let e : F.obj g ≅ F.obj h := @asIso _ _ (X.hom ≫ g) _ a ‹IsIso a› ≪≫
    (@asIso _ _ (X.hom ≫ h) _ b ‹IsIso b›).symm
  refine homMk_eq (F.preimageIso e) ?_
  rw [show X.hom ◁ (F.preimageIso e).hom = F.map (F.preimageIso e).hom from rfl,
    Functor.preimageIso_hom, Functor.map_preimage]
  exact (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (IsIso.inv_hom_id b)).trans (Category.comp_id a))

/-- An object with invertible 1-morphism has a tight arrow to each object. -/
theorem exists_tight_of_isInvertible (hX : IsInvertible X.hom) (Y : BicatCoslice o) :
    ∃ r : X ⟶ Y, IsTight r := by
  obtain ⟨k, ⟨i⟩, ⟨-⟩⟩ := hX
  let a : X.hom ≫ k ≫ Y.hom ≅ Y.hom :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso i.symm Y.hom ≪≫ λ_ Y.hom
  exact ⟨_, isTight_homMk (X := X) (k ≫ Y.hom) a.hom⟩

/-- An arrow is strong when its 1-morphism and its cell are invertible. -/
def IsStrong (r : X ⟶ Y) : Prop :=
  ∃ (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom), r = homMk g a ∧ IsInvertible g ∧ IsIso a

/-- Strong arrows are tight. -/
theorem IsStrong.isTight {r : X ⟶ Y} (hr : IsStrong r) : IsTight r :=
  let ⟨g, a, e, _, h⟩ := hr
  ⟨g, a, e, h⟩

/-- Strong arrows are isomorphisms. -/
theorem IsStrong.isIso_arrow {r : X ⟶ Y} (hr : IsStrong r) : IsIso r := by
  obtain ⟨g, a, rfl, ⟨g', ⟨i⟩, ⟨j⟩⟩, _⟩ := hr
  exact isIso_homMk g g' i.symm j a

/-- Identities are strong. -/
theorem isStrong_id (X : BicatCoslice o) : IsStrong (𝟙 X) :=
  ⟨_, _, id_eq_homMk X, CobordismLow.DimensionTwo.DualPart.isInvertible_id _, inferInstance⟩

/-- Arrows between equal objects are strong. -/
theorem isStrong_eqToHom (h : X = Y) : IsStrong (eqToHom h) := by
  subst h
  exact isStrong_id X

/-- Composites of strong arrows are strong. -/
theorem IsStrong.comp {r : X ⟶ Y} {s : Y ⟶ Z} (hr : IsStrong r) (hs : IsStrong s) :
    IsStrong (r ≫ s) := by
  obtain ⟨g, a, rfl, hg, _⟩ := hr
  obtain ⟨h, b, rfl, hh, _⟩ := hs
  exact ⟨_, _, homMk_comp g a h b, hg.comp hh, inferInstance⟩

/-- Pseudofunctors keep invertible 1-morphisms. -/
theorem isInvertible_map {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor B D) {x y : B}
    {f : x ⟶ y} (hf : IsInvertible f) : IsInvertible (F.map f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨F.map g, ⟨(F.mapId x).symm ≪≫ F.map₂Iso i ≪≫ F.mapComp f g⟩,
    ⟨(F.mapComp g f).symm ≪≫ F.map₂Iso j ≪≫ F.mapId y⟩⟩

/-- Pseudofunctors keep strong arrows. -/
theorem IsStrong.map {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor B D) {o' : D}
    (ho : F.obj o = o') {r : X ⟶ Y} (hr : IsStrong r) :
    IsStrong ((BicatCoslice.map F ho).map r) := by
  subst ho
  obtain ⟨g, a, rfl, hg, _⟩ := hr
  exact ⟨_, _, map_homMk F g a, isInvertible_map F hg,
    inferInstanceAs (IsIso ((F.mapComp X.hom g).inv ≫ F.map₂ a))⟩

/-- An arrow is universal when the cells into its 1-morphism are, through it, all cells filling
triangles with the same ends. -/
def IsUniversal (r : X ⟶ Y) : Prop :=
  ∃ (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom), r = homMk g a ∧
    ∀ n : X.obj ⟶ Y.obj, Function.Bijective fun η : n ⟶ g ↦ X.hom ◁ η ≫ a

/-- Universality does not depend on the triangle of the arrow. -/
theorem IsUniversal.bijective {g : X.obj ⟶ Y.obj} {a : X.hom ≫ g ⟶ Y.hom}
    (h : IsUniversal (homMk g a)) (n : X.obj ⟶ Y.obj) :
    Function.Bijective fun η : n ⟶ g ↦ X.hom ◁ η ≫ a := by
  obtain ⟨g', a', e, h'⟩ := h
  obtain ⟨θ, hθ⟩ := homMk_eq_iff.1 e
  convert (h' n).comp θ.homToEquiv.bijective using 1
  funext η
  simp [← hθ]

/-- A triangle with the stated property gives a universal arrow. -/
theorem isUniversal_homMk {g : X.obj ⟶ Y.obj} {a : X.hom ≫ g ⟶ Y.hom}
    (h : ∀ n : X.obj ⟶ Y.obj, Function.Bijective fun η : n ⟶ g ↦ X.hom ◁ η ≫ a) :
    IsUniversal (homMk g a) :=
  ⟨g, a, rfl, h⟩

/-- A counit followed by a tight arrow out of the identity is universal. -/
theorem isUniversal_comp_tight {l : X.obj ⟶ o} (adj : Adjunction l X.hom)
    {r : X ⟶ ⟨o, 𝟙 o⟩}
    (hr : r = homMk (Y := (⟨o, 𝟙 o⟩ : BicatCoslice o)) l adj.counit)
    {s : (⟨o, 𝟙 o⟩ : BicatCoslice o) ⟶ Z} (hs : IsTight s) : IsUniversal (r ≫ s) := by
  obtain ⟨k, c, rfl, _⟩ := hs
  subst hr
  rw [homMk_comp]
  refine isUniversal_homMk fun n ↦ ?_
  let c' : k ≅ Z.hom := (λ_ k).symm ≪≫ asIso c
  convert (Iso.homToEquiv c' (Z := X.hom ≫ n)).bijective.comp
    (adj.homEquiv₁ (g := n) (h := k)).bijective using 1
  funext η
  simp [c', Adjunction.homEquiv₁_apply]

end FusionFieldTheory.BicatCoslice
