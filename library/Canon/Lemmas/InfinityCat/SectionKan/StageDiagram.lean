import Canon.Lemmas.InfinityCat.SectionKan.Stage

/-!
# Diagrams on a stage

A diagram on the subcategory, one on the category and a transformation from the first to the
restriction of the second give a diagram on the stage, in which the transformation is the value at
the maps from time `0` to time `1`.

## Main definitions

* `InfinityCat.SectionKan.Stage.ofTransformation`
-/

universe v v' u u'

open CategoryTheory

namespace InfinityCat.SectionKan.Stage

variable {B : Type u} [Category.{v} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] {A : Type u'} [Category.{v'} A]

variable (Fb : Bottom O W ⥤ A) (Ft : B ⥤ A) (η : Fb ⟶ bottom O W ⋙ proj O W ⋙ Ft)

/-- The object of a diagram on the stage. -/
def ofTransformationObj : Stage O W → A
  | ⟨b, 0, h⟩ => Fb.obj ⟨⟨b, 0, h⟩, rfl⟩
  | ⟨b, 1, _⟩ => Ft.obj b

/-- The map of a diagram on the stage. -/
def ofTransformationMap : ∀ {a b : Stage O W}, (a ⟶ b) →
    (ofTransformationObj Fb Ft a ⟶ ofTransformationObj Fb Ft b)
  | ⟨_, 0, _⟩, ⟨_, 0, _⟩, f => Fb.map (ObjectProperty.homMk f)
  | ⟨a, 0, h⟩, ⟨_, 1, _⟩, f => η.app ⟨⟨a, 0, h⟩, rfl⟩ ≫ Ft.map f.1
  | ⟨_, 1, _⟩, ⟨_, 0, _⟩, f => absurd (show (1 : Fin 2) ≤ 0 from f.2.1) (by decide)
  | ⟨_, 1, _⟩, ⟨_, 1, _⟩, f => Ft.map f.1

/-- The diagram on the stage of a transformation. -/
def ofTransformation : Stage O W ⥤ A where
  obj := ofTransformationObj Fb Ft
  map := ofTransformationMap Fb Ft η
  map_id := by
    rintro ⟨a, t, h⟩
    match t, h with
    | 0, h => exact Fb.map_id _
    | 1, h => exact Ft.map_id _
  map_comp := by
    rintro ⟨a, ta, ha⟩ ⟨b, tb, hb⟩ ⟨c, tc, hc⟩ f g
    match ta, ha, tb, hb, tc, hc with
    | 1, _, 0, _, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from f.2.1) (by decide)
    | 1, _, 0, _, 1, _ => exact absurd (show (1 : Fin 2) ≤ 0 from f.2.1) (by decide)
    | 0, _, 1, _, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from g.2.1) (by decide)
    | 1, _, 1, _, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from g.2.1) (by decide)
    | 0, ha, 0, hb, 0, hc =>
      exact Fb.map_comp (X := ⟨⟨a, 0, ha⟩, rfl⟩) (Y := ⟨⟨b, 0, hb⟩, rfl⟩)
        (Z := ⟨⟨c, 0, hc⟩, rfl⟩) (ObjectProperty.homMk f) (ObjectProperty.homMk g)
    | 0, ha, 0, hb, 1, _ =>
      let φ : (⟨⟨a, 0, ha⟩, rfl⟩ : Bottom O W) ⟶ ⟨⟨b, 0, hb⟩, rfl⟩ := ObjectProperty.homMk f
      exact (congrArg (η.app _ ≫ ·) (Ft.map_comp f.1 g.1)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ft.map g.1) (η.naturality φ).symm)).trans
          (Category.assoc _ _ _))
    | 0, _, 1, _, 1, _ =>
      exact (congrArg (η.app _ ≫ ·) (Ft.map_comp f.1 g.1)).trans (Category.assoc _ _ _).symm
    | 1, _, 1, _, 1, _ => exact Ft.map_comp f.1 g.1

/-- At time `0` it is the first diagram. -/
theorem bottom_ofTransformation : bottom O W ⋙ ofTransformation Fb Ft η = Fb :=
  CategoryTheory.Functor.hext
    (fun a => by
      obtain ⟨⟨a, t, h⟩, ht⟩ := a
      obtain rfl : t = 0 := ht
      rfl)
    fun a b f => by
      obtain ⟨⟨a, t, h⟩, ht⟩ := a
      obtain rfl : t = 0 := ht
      obtain ⟨⟨b, t, h'⟩, ht⟩ := b
      obtain rfl : t = 0 := ht
      exact HEq.rfl

/-- At time `1` it is the second diagram. -/
theorem top_ofTransformation : top O W ⋙ ofTransformation Fb Ft η = Ft :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

end InfinityCat.SectionKan.Stage
