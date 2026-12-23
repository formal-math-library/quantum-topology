import Canon.Lemmas.DefectTQFT.Gray.BuilderDuals
import Canon.Lemmas.DefectTQFT.Gray.StrictPivotalOfUnit

/-!
# Identifications of equal cells

An arrow is an identification if it goes between equal objects and is the arrow of this equality.
Identifications are closed under composition, inverses, whiskering, mates and the operations of a
Gray category, so the composites in the axioms of the triangulators are identifications over an
identity 1-morphism whose triangulator is one.

## Main definitions

* `FurtherTheory.GrayDuals.IsIdentification`.

## Main results

* `FurtherTheory.GrayDuals.IsIdentification.compTriangulator`,
  `FurtherTheory.GrayDuals.IsIdentification.twistLoop`.
-/

universe w v u u₀

open CategoryTheory Bicategory DefectTQFT

namespace FurtherTheory.GrayDuals

/-- The arrow identifies two equal objects. -/
def IsIdentification {C : Type*} [Category C] {x y : C} (φ : x ⟶ y) : Prop :=
  ∃ h : x = y, φ = eqToHom h

namespace IsIdentification

section Category

variable {C : Type*} [Category C] {x y z : C}

/-- Two identifications of the same objects are equal. -/
theorem eq {φ ψ : x ⟶ y} (h : IsIdentification φ) (h' : IsIdentification ψ) : φ = ψ :=
  h.choose_spec.trans h'.choose_spec.symm

/-- The arrow of an equality is an identification. -/
theorem eqToHom (h : x = y) : IsIdentification (eqToHom h) := ⟨h, rfl⟩

/-- Identifications compose. -/
theorem comp {φ : x ⟶ y} {ψ : y ⟶ z} (h : IsIdentification φ) (h' : IsIdentification ψ) :
    IsIdentification (φ ≫ ψ) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, by simp⟩

/-- The inverse of an identification is one. -/
theorem inv {e : x ≅ y} (h : IsIdentification e.hom) : IsIdentification e.inv := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, ?_⟩
  have := e.inv_hom_id
  rwa [h, eqToHom_refl, Category.comp_id] at this

end Category

section Bicategory

variable {B : Type*} [Bicategory B] {x y z : B}

/-- Whiskering on the left keeps identifications. -/
theorem whiskerLeft (w : x ⟶ y) {f g : y ⟶ z} {φ : f ⟶ g} (h : IsIdentification φ) :
    IsIdentification (w ◁ φ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp⟩

/-- Whiskering on the right keeps identifications. -/
theorem whiskerRight {f g : x ⟶ y} {φ : f ⟶ g} (h : IsIdentification φ) (w : y ⟶ z) :
    IsIdentification (φ ▷ w) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp⟩

end Bicategory

section Gray

variable {G : GrayData.{w, v, u, u₀}} {a b c : G.Obj}

/-- A 1-morphism in front of an identification of 2-morphisms gives one. -/
theorem lmap₂ (f : G.Hom a b) {g g' : G.Hom b c} {Y Y' : g ⟶ g'} {θ : Y ⟶ Y'}
    (h : IsIdentification θ) : IsIdentification (G.lmap₂ f θ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp [G.lmap₂_id]⟩

/-- A 1-morphism behind an identification of 2-morphisms gives one. -/
theorem rmap₂ {f f' : G.Hom a b} {X X' : f ⟶ f'} {η : X ⟶ X'} (h : IsIdentification η)
    (g : G.Hom b c) : IsIdentification (G.rmap₂ η g) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp [G.rmap₂_id]⟩

/-- Passing an identification through a 2-morphism is an identification. -/
theorem tens {f f' : G.Hom a b} {g g' : G.Hom b c} {X : f ⟶ f'} (h : IsIdentification X)
    (Y : g ⟶ g') : IsIdentification (G.tens X Y).hom := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, G.tens_id_left f Y⟩

/-- A 1-morphism in front of an identification of 1-morphisms gives one. -/
theorem lmap (f : G.Hom a b) {g g' : G.Hom b c} {Y : g ⟶ g'} (h : IsIdentification Y) :
    IsIdentification (G.lmap f Y) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, GrayData.lmap_eqToHom f rfl⟩

variable (D : G.FoldData)

/-- The mate of an identification is one. -/
theorem mate {f g : G.Hom a b} {X Y : f ⟶ g} {φ : X ⟶ Y} (h : IsIdentification φ) :
    IsIdentification ((D.pivotal a b).toRightDuals.mate φ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, (unit_comp_eq_iff ((D.pivotal a b).adj X) ((D.pivotal a b).adj X) (𝟙 _) (𝟙 X)).1
    (by simp)⟩

/-- The fold of an identity is an identification. -/
theorem fold (a : G.Obj) : IsIdentification (D.fold (G.id a)) := by
  have hs : G.obj (D.sharp (G.id a)) (G.id a) = G.id a := by rw [D.sharp_id, G.id_obj]
  refine ⟨hs.symm, eq_of_heq ((D.fold_id a).trans ?_)⟩
  generalize G.obj (D.sharp (G.id a)) (G.id a) = x at hs
  subst hs; rfl

/-- The opposite fold of an identity is an identification. -/
theorem ev (a : G.Obj) : IsIdentification (D.ev (G.id a)) := by
  have h : IsIdentification (D.fold (D.sharp (G.id a))) := by
    rw [D.sharp_id]; exact fold D a
  obtain ⟨e, h⟩ := h
  exact (eqToHom _).comp ⟨_, (congrArg _ h).trans (D.dual_eqToHom e)⟩

variable (T : ∀ {a b : G.Obj} (f : G.Hom a b), D.zorro f ≅ GrayData.straight f)

/-- Over an identity 1-morphism whose triangulator is an identification, so is the composite of
triangulators in the axiom of products. -/
theorem compTriangulator {a : G.Obj} (h : IsIdentification (T (G.id a)).hom) :
    IsIdentification (D.compTriangulator T (G.id a) (G.id a)) := by
  unfold GrayData.FoldData.compTriangulator
  exact (eqToHom _).comp ((whiskerLeft _ (whiskerRight (tens (lmap _ (ev D a)) _).inv _)).comp
    ((eqToHom _).comp ((whiskerLeft _ (whiskerRight (lmap₂ _ h) _)).comp
      ((whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerRight (rmap₂ h _) _)))).comp
        (eqToHom _)))))

/-- Over an identity 1-morphism whose triangulator is an identification, so is the loop in the
untwisting axiom. -/
theorem twistLoop {a : G.Obj} (h : IsIdentification (T (G.id a)).hom) :
    IsIdentification (D.twistLoop T (G.id a)) := by
  have hs : IsIdentification (T (D.sharp (G.id a))).hom := by
    rw [D.sharp_id]; exact h
  unfold GrayData.FoldData.twistLoop
  exact (eqToHom _).comp ((whiskerLeft _ (whiskerLeft _ (whiskerRight (lmap₂ _ h.inv) _))).comp
    ((eqToHom _).comp ((whiskerLeft _ (whiskerRight (tens (fold D a) _) _)).comp ((eqToHom _).comp
      ((whiskerLeft _ (whiskerLeft _ (whiskerRight (rmap₂ (mate D hs.inv) _) _))).comp
        (eqToHom _))))))

end Gray

end IsIdentification

end FurtherTheory.GrayDuals
