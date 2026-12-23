/-
Transformations at the 1-morphisms between given objects.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Transformations at given objects

A transformation along a pseudofunctor `J` that is natural for all 2-morphisms between values of `J`
extends to the 1-morphisms that are retracts of values.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectTrans`: transformations at the 1-morphisms between given
  objects.
* `FurtherProofs.EmergentFermions.exists_squares_of_retract`: the extension.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]

/-- A transformation of two pseudofunctors at the 1-morphisms between given objects. -/
structure ObjectTrans {ι : Type*} (R : ι → M) (F F' : M ⥤ᵖ N) where
  /-- The components. -/
  app (i : ι) : F.obj (R i) ⟶ F'.obj (R i)
  /-- The squares. -/
  naturality {i j : ι} (c : R i ⟶ R j) : F.map c ≫ app j ≅ app i ≫ F'.map c
  naturality_naturality {i j : ι} {c d : R i ⟶ R j} (η : c ⟶ d) :
    F.map₂ η ▷ app j ≫ (naturality d).hom = (naturality c).hom ≫ app i ◁ F'.map₂ η
  naturality_comp {i j l : ι} (c : R i ⟶ R j) (d : R j ⟶ R l) :
    (naturality (c ≫ d)).hom ≫ app i ◁ (F'.mapComp c d).hom =
      (F.mapComp c d).hom ▷ app l ≫ (α_ _ _ _).hom ≫ F.map c ◁ (naturality d).hom ≫
        (α_ _ _ _).inv ≫ (naturality c).hom ▷ F'.map d ≫ (α_ _ _ _).hom

section Square

variable {F F' : M ⥤ᵖ N} {X Y : M} {x m y m' : X ⟶ Y} {u : F.obj Y ⟶ F'.obj Y}
  {v : F.obj X ⟶ F'.obj X}

/-- The square at a retract of a 1-morphism. -/
@[simps, reducible]
def retractSquare (r : Retract x m) (n : F.map m ≫ u ≅ v ≫ F'.map m)
    (h : F.map₂ (r.r ≫ r.i) ▷ u ≫ n.hom = n.hom ≫ v ◁ F'.map₂ (r.r ≫ r.i)) :
    F.map x ≫ u ≅ v ≫ F'.map x where
  hom := F.map₂ r.i ▷ u ≫ n.hom ≫ v ◁ F'.map₂ r.r
  inv := v ◁ F'.map₂ r.i ≫ n.inv ≫ F.map₂ r.r ▷ u
  hom_inv_id := by
    simp only [Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, ← reassoc_of% h]
    simp [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, reassoc_of% h]
    simp [← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]

/-- Squares at retracts are natural. -/
theorem retractSquare_natural (r : Retract x m) (r' : Retract y m')
    {n : F.map m ≫ u ≅ v ≫ F'.map m} {n' : F.map m' ≫ u ≅ v ≫ F'.map m'} (η : x ⟶ y)
    (h : F.map₂ (r.r ≫ η ≫ r'.i) ▷ u ≫ n'.hom = n.hom ≫ v ◁ F'.map₂ (r.r ≫ η ≫ r'.i)) :
    F.map₂ η ▷ u ≫ F.map₂ r'.i ▷ u ≫ n'.hom ≫ v ◁ F'.map₂ r'.r =
      (F.map₂ r.i ▷ u ≫ n.hom ≫ v ◁ F'.map₂ r.r) ≫ v ◁ F'.map₂ η := by
  have e : η ≫ r'.i = r.i ≫ r.r ≫ η ≫ r'.i := by simp
  rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, e, PrelaxFunctor.map₂_comp,
    comp_whiskerRight, Category.assoc, reassoc_of% h]
  simp [← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]

end Square

section Comp

variable {F F' : M ⥤ᵖ N} {X Y Z : M} {x m : X ⟶ Y} {y m' : Y ⟶ Z} {mm : X ⟶ Z}
  {v : F.obj X ⟶ F'.obj X} {u : F.obj Y ⟶ F'.obj Y} {w : F.obj Z ⟶ F'.obj Z}

/-- Retracts compose. -/
@[simps, reducible]
def retractComp (r : Retract x m) (r' : Retract y m') (i : mm ≅ m ≫ m') : Retract (x ≫ y) mm where
  i := r.i ▷ y ≫ m ◁ r'.i ≫ i.inv
  r := i.hom ≫ m ◁ r'.r ≫ r.r ▷ y
  retract := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, r'.retract, Bicategory.whiskerLeft_id,
      Category.id_comp, ← comp_whiskerRight, r.retract, id_whiskerRight]

/-- Squares at retracts compose. -/
theorem retractSquare_comp (r : Retract x m) (r' : Retract y m') (i : mm ≅ m ≫ m')
    {n : F.map m ≫ u ≅ v ≫ F'.map m} {n' : F.map m' ≫ w ≅ u ≫ F'.map m'}
    {nn : F.map mm ≫ w ≅ v ≫ F'.map mm}
    (h : nn.hom ≫ v ◁ (F'.map₂ i.hom ≫ (F'.mapComp m m').hom) =
      (F.map₂ i.hom ≫ (F.mapComp m m').hom) ▷ w ≫ (α_ _ _ _).hom ≫ F.map m ◁ n'.hom ≫
        (α_ _ _ _).inv ≫ n.hom ▷ F'.map m' ≫ (α_ _ _ _).hom) :
    (F.map₂ (retractComp r r' i).i ▷ w ≫ nn.hom ≫ v ◁ F'.map₂ (retractComp r r' i).r) ≫
        v ◁ (F'.mapComp x y).hom =
      (F.mapComp x y).hom ▷ w ≫ (α_ _ _ _).hom ≫
        F.map x ◁ (F.map₂ r'.i ▷ w ≫ n'.hom ≫ u ◁ F'.map₂ r'.r) ≫ (α_ _ _ _).inv ≫
          (F.map₂ r.i ▷ u ≫ n.hom ≫ v ◁ F'.map₂ r.r) ▷ F'.map y ≫ (α_ _ _ _).hom := by
  have h' : nn.hom ≫ v ◁ F'.map₂ i.hom =
      (F.map₂ i.hom ≫ (F.mapComp m m').hom) ▷ w ≫ (α_ _ _ _).hom ≫ F.map m ◁ n'.hom ≫
        (α_ _ _ _).inv ≫ n.hom ▷ F'.map m' ≫ (α_ _ _ _).hom ≫ v ◁ (F'.mapComp m m').inv := by
    rw [← cancel_mono (v ◁ (F'.mapComp m m').hom)]
    simpa using h
  simp only [PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% h', comp_whiskerRight]
  simp
  rw [← comp_whiskerRight_assoc (F.map₂ i.inv), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

end Comp

/-- A transformation along `J` that is natural for all 2-morphisms between values extends to the
1-morphisms that are retracts of values. -/
theorem exists_squares_of_retract {A : Type u₃} [Bicategory.{w₃, v₃} A] {J : A ⥤ᵖ M}
    {F F' : M ⥤ᵖ N} (t : J.comp F ⟶ J.comp F')
    (hJ : ∀ {a b : A} (x : J.obj a ⟶ J.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (J.map f)))
    (ht : ∀ {a b : A} {f g : a ⟶ b} (η : J.map f ⟶ J.map g),
      F.map₂ η ▷ t.app b ≫ (t.naturality g).hom = (t.naturality f).hom ≫ t.app a ◁ F'.map₂ η) :
    ∃ s : ObjectTrans J.obj F F', ∃ e : ∀ a, s.app a ≅ t.app a, ∀ {a b : A} (f : a ⟶ b),
      F.map (J.map f) ◁ (e b).hom ≫ (t.naturality f).hom =
        (s.naturality (J.map f)).hom ≫ (e a).hom ▷ F'.map (J.map f) := by
  let u (a : A) : F.obj (J.obj a) ⟶ F'.obj (J.obj a) := t.app a
  let n {a b : A} (f : a ⟶ b) : F.map (J.map f) ≫ u b ≅ u a ≫ F'.map (J.map f) := t.naturality f
  have hn {a b : A} {f g : a ⟶ b} (η : J.map f ⟶ J.map g) :
      F.map₂ η ▷ u b ≫ (n g).hom = (n f).hom ≫ u a ◁ F'.map₂ η := ht η
  let v {a b : A} (x : J.obj a ⟶ J.obj b) : a ⟶ b := (hJ x).choose
  let r {a b : A} (x : J.obj a ⟶ J.obj b) : Retract x (J.map (v x)) := (hJ x).choose_spec.some
  refine ⟨⟨u, fun x => retractSquare (r x) (n (v x)) (hn _),
    fun η => retractSquare_natural _ _ η (hn _), fun {a b c} x y => ?_⟩, fun a => Iso.refl _,
    fun {a b} f => ?_⟩
  · let i := J.mapComp (v x) (v y)
    have h := retractSquare_natural (r (x ≫ y)) (retractComp (r x) (r y) i)
      (𝟙 (x ≫ y)) (hn (f := v (x ≫ y)) (g := v x ≫ v y) _)
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id] at h
    rw [retractSquare_hom, ← h]
    exact retractSquare_comp (r x) (r y) i (t.naturality_comp (v x) (v y))
  · have h := retractSquare_natural (r (J.map f)) (Retract.refl (J.map f)) (𝟙 (J.map f)) (hn _)
    simp only [Retract.refl_i, Retract.refl_r, PrelaxFunctor.map₂_id, id_whiskerRight,
      Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id] at h
    change F.map (J.map f) ◁ 𝟙 (u b) ≫ (n f).hom =
      (retractSquare (r (J.map f)) (n (v (J.map f))) (hn _)).hom ≫ 𝟙 (u a) ▷ F'.map (J.map f)
    rw [Bicategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id,
      retractSquare_hom, ← h]

end FurtherProofs.EmergentFermions

end
