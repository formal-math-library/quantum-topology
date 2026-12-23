import Canon.Other.Proofs.Category.LinearExtension.Linear

/-!
# Linear functors on a full subcategory of a linear extension

A functor from a full subcategory of a category `C` extends to linear combinations of morphisms: to
the full subcategory of the linear extension of `C` on the same objects.

## Main results

* `Published3.Links.LinearExtension.liftSubcategory`: the extension.
* `Published3.Links.LinearExtension.full_liftSubcategory`: the extension of a full functor is full.
-/

open CategoryTheory

universe v u v₁ u₁ r

noncomputable section

namespace Published3.Links.LinearExtension

open Canon.LinearExtension

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  {P : ObjectProperty C} (F : P.FullSubcategory ⥤ D)

variable (P) in
/-- The full subcategory of the linear extension on the objects of a full subcategory. -/
abbrev Subcategory : Type _ :=
  ObjectProperty.FullSubcategory fun X : Canon.LinearExtension R C => P X.obj

variable {R} in
/-- An object of the subcategory of the linear extension as one of the subcategory. -/
abbrev under (X : Subcategory R P) : P.FullSubcategory :=
  ⟨X.obj.obj, X.property⟩

variable {R} in
/-- The value of a single morphism. -/
def mapSingle {X Y : Subcategory R P} (g : X.obj.obj ⟶ Y.obj.obj) :
    Free.of R (F.obj (under X)) ⟶ Free.of R (F.obj (under Y)) :=
  (Free.embedding R D).map (F.map (ObjectProperty.homMk (X := under X) (Y := under Y) g))

/-- The value of a linear combination of morphisms. -/
def mapCombination (X Y : Subcategory R P) :
    (X.obj ⟶ Y.obj) →ₗ[R] (Free.of R (F.obj (under X)) ⟶ Free.of R (F.obj (under Y))) :=
  Finsupp.linearCombination R fun g : X.obj.obj ⟶ Y.obj.obj => mapSingle F g

variable {R} in
/-- The linear combination of one morphism has the value of this morphism. -/
theorem mapCombination_ofHom {X Y : Subcategory R P} (g : X.obj.obj ⟶ Y.obj.obj) :
    mapCombination R F X Y (ofHom g) = mapSingle F g :=
  (Finsupp.linearCombination_single R 1 g).trans (one_smul R _)

variable {R} in
/-- The value of a composite. -/
theorem mapSingle_comp {X Y Z : Subcategory R P} (f : X.obj.obj ⟶ Y.obj.obj)
    (g : Y.obj.obj ⟶ Z.obj.obj) : (mapSingle F (f ≫ g) : _ ⟶ Free.of R (F.obj (under Z))) =
      mapSingle F f ≫ mapSingle F g :=
  (congrArg (Free.embedding R D).map (F.map_comp
    (ObjectProperty.homMk (X := under X) (Y := under Y) f)
    (ObjectProperty.homMk (Y := under Z) g))).trans ((Free.embedding R D).map_comp _ _)

/-- **The linear extension of a functor on a full subcategory.** -/
def liftSubcategory : Subcategory R P ⥤ Free R D where
  obj X := Free.of R (F.obj (under X))
  map {X Y} f := mapCombination R F X Y f.hom
  map_id X := (mapCombination_ofHom F (𝟙 X.obj.obj)).trans
    ((congrArg (Free.embedding R D).map (F.map_id (under X))).trans ((Free.embedding R D).map_id _))
  map_comp {X Y Z} f g := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    show mapCombination R F X Z (f ≫ g) = mapCombination R F X Y f ≫ mapCombination R F Y Z g
    induction f using hom_induction with
    | zero => simp
    | add f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf']
    | smul a f =>
      induction g using hom_induction with
      | zero => simp
      | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg']
      | smul b g =>
        simp only [Linear.smul_comp, Linear.comp_smul, map_smul, ← ofHom_comp, mapCombination_ofHom]
        exact congrArg (fun x => b • a • x) (mapSingle_comp F f g)

/-- The extension of a full functor is full. -/
instance full_liftSubcategory [F.Full] : (liftSubcategory R F).Full where
  map_surjective {X Y} g := by
    suffices h : ∃ f, mapCombination R F X Y f = g from
      ⟨ObjectProperty.homMk h.choose, h.choose_spec⟩
    induction g using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ _ _⟩
    | single h c =>
      obtain ⟨g, rfl⟩ := F.map_surjective h
      refine ⟨c • ofHom g.hom, (map_smul _ _ _).trans ?_⟩
      rw [mapCombination_ofHom]
      exact (Finsupp.smul_single c _ _).trans (congrArg _ (mul_one c))

end Published3.Links.LinearExtension
