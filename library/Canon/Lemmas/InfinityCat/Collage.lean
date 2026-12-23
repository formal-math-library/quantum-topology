import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The collage of a functor

The collage of a functor `G : C ⥤ D` is the category whose objects are those of `D` and those
of `C`, and in which the morphisms from an object `d` of `D` to an object `c` of `C` are the
morphisms `d ⟶ G.obj c`.  It contains `D` and `C` as full subcategories, `D` is a retract of it
through a functor that is `G` on `C`, and when `G` has a left adjoint `L`, so is `C`, through
a functor that is `L` on `D`.

## Main definitions

* `InfinityCat.Collage G`: the collage, with the inclusions `Collage.inl G` and `Collage.inr G`.
* `InfinityCat.Collage.retraction G`, `InfinityCat.Collage.counit G`: the retraction onto `D`
  and the natural transformation from it to the identity.
* `InfinityCat.Collage.reflection adj`, `InfinityCat.Collage.unit adj`: for an adjunction
  `adj : L ⊣ G`, the retraction onto `C` and the natural transformation from the identity to
  it.
-/

universe v u

open CategoryTheory

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The collage of a functor `G : C ⥤ D`: its objects are the objects of `D` and the objects
of `C`, the morphisms between two objects of `D`, or of `C`, are those of `D`, or of `C`, the
morphisms from an object `d` of `D` to an object `c` of `C` are the morphisms `d ⟶ G.obj c`,
and there is no morphism from an object of `C` to an object of `D`. -/
def Collage (_G : C ⥤ D) : Type u := D ⊕ C

namespace Collage

variable (G : C ⥤ D)

/-- The morphisms of the collage. -/
def Hom : Collage G → Collage G → Type v
  | .inl d, .inl d' => d ⟶ d'
  | .inl d, .inr c => d ⟶ G.obj c
  | .inr _, .inl _ => PEmpty
  | .inr c, .inr c' => c ⟶ c'

/-- The identities of the collage. -/
def id : ∀ X : Collage G, Hom G X X
  | .inl d => 𝟙 d
  | .inr c => 𝟙 c

/-- The composition of the collage. -/
def comp : ∀ {X Y Z : Collage G}, Hom G X Y → Hom G Y Z → Hom G X Z
  | .inl _, .inl _, .inl _ => fun f g ↦ f ≫ g
  | .inl _, .inl _, .inr _ => fun f g ↦ f ≫ g
  | .inl _, .inr _, .inr _ => fun f g ↦ f ≫ G.map g
  | .inr _, .inr _, .inr _ => fun f g ↦ f ≫ g
  | .inr _, .inl _, _ => fun f _ ↦ PEmpty.elim f
  | _, .inr _, .inl _ => fun _ g ↦ PEmpty.elim g

/-- The collage of a functor is a category. -/
instance : Category.{v} (Collage G) where
  Hom := Hom G
  id := id G
  comp := comp G
  id_comp := by
    rintro (_ | _) (_ | _) f
    · exact Category.id_comp (obj := D) _
    · exact Category.id_comp (obj := D) _
    · exact PEmpty.elim f
    · exact Category.id_comp (obj := C) _
  comp_id := by
    rintro (_ | _) (_ | _) f
    · exact Category.comp_id (obj := D) _
    · exact (congrArg (f ≫ ·) (G.map_id _)).trans (Category.comp_id (obj := D) _)
    · exact PEmpty.elim f
    · exact Category.comp_id (obj := C) _
  assoc := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _) f g h
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h | skip
    · exact Category.assoc (obj := D) _ _ _
    · exact Category.assoc (obj := D) _ _ _
    · exact Category.assoc (obj := D) _ _ _
    · exact (Category.assoc (obj := D) _ _ _).trans (congrArg (f ≫ ·) (G.map_comp _ _).symm)
    · exact Category.assoc (obj := C) _ _ _

/-- The inclusion of `D` into the collage. -/
def inl : D ⥤ Collage G where
  obj := Sum.inl
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of `C` into the collage. -/
def inr : C ⥤ Collage G where
  obj := Sum.inr
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The retraction of the collage onto `D`, which is `G` on `C`. -/
def retraction : Collage G ⥤ D where
  obj
    | Sum.inl d => d
    | Sum.inr c => G.obj c
  map {X Y} := match X, Y with
    | Sum.inl _, Sum.inl _ => fun f ↦ f
    | Sum.inl _, Sum.inr _ => fun f ↦ f
    | Sum.inr _, Sum.inr _ => fun f ↦ G.map f
    | Sum.inr _, Sum.inl _ => fun f ↦ PEmpty.elim f
  map_id := by
    rintro (_ | _)
    · rfl
    · exact G.map_id _
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _) f g
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | skip
    · rfl
    · rfl
    · rfl
    · exact G.map_comp _ _

/-- The natural transformation from the retraction onto `D`, followed by the inclusion of
`D`, to the identity of the collage: at an object `c` of `C` it is the identity of `G.obj c`,
seen as a morphism from `G.obj c` to `c`. -/
def counit : retraction G ⋙ inl G ⟶ 𝟭 (Collage G) where
  app
    | Sum.inl d => (𝟙 d : d ⟶ d)
    | Sum.inr c => (𝟙 (G.obj c) : G.obj c ⟶ G.obj c)
  naturality := by
    rintro (_ | _) (_ | _) f
    · exact (Category.comp_id (obj := D) _).trans (Category.id_comp (obj := D) _).symm
    · exact (Category.comp_id (obj := D) _).trans (Category.id_comp (obj := D) _).symm
    · exact PEmpty.elim f
    · exact (Category.comp_id (obj := D) _).trans (Category.id_comp (obj := D) _).symm

/-- The retraction onto `D` sends the components of `Collage.counit G` to identities. -/
lemma whiskerRight_counit_retraction :
    Functor.whiskerRight (counit G) (retraction G) = 𝟙 (retraction G) := by
  ext (_ | _)
  · rfl
  · rfl

variable {G} {L : D ⥤ C} (adj : L ⊣ G)

/-- The reflection of the collage of a right adjoint `G` onto `C`, which is the left adjoint
on `D`. -/
def reflection : Collage G ⥤ C where
  obj
    | Sum.inl d => L.obj d
    | Sum.inr c => c
  map {X Y} := match X, Y with
    | Sum.inl _, Sum.inl _ => fun f ↦ L.map f
    | Sum.inl _, Sum.inr _ => fun f ↦ (adj.homEquiv _ _).symm f
    | Sum.inr _, Sum.inr _ => fun f ↦ f
    | Sum.inr _, Sum.inl _ => fun f ↦ PEmpty.elim f
  map_id := by
    rintro (_ | _)
    · exact L.map_id _
    · rfl
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _) f g
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | skip
    · exact L.map_comp _ _
    · exact adj.homEquiv_naturality_left_symm _ _
    · exact adj.homEquiv_naturality_right_symm _ _
    · rfl

/-- The natural transformation from the identity of the collage of a right adjoint `G` to the
reflection onto `C` followed by the inclusion of `C`: at an object `d` of `D` it is the unit
of the adjunction at `d`. -/
def unit : 𝟭 (Collage G) ⟶ reflection adj ⋙ inr G where
  app
    | Sum.inl d => (adj.unit.app d : d ⟶ G.obj (L.obj d))
    | Sum.inr c => (𝟙 c : c ⟶ c)
  naturality := by
    rintro (d | c) (d' | c') f
    · exact adj.unit.naturality _
    · change d ⟶ G.obj c' at f
      change f ≫ G.map (𝟙 c') = adj.unit.app d ≫ G.map ((adj.homEquiv d c').symm f)
      rw [G.map_id, Category.comp_id]
      exact ((adj.homEquiv_unit d c' _).symm.trans ((adj.homEquiv d c').apply_symm_apply f)).symm
    · exact PEmpty.elim f
    · exact (Category.comp_id (obj := C) _).trans (Category.id_comp (obj := C) _).symm

/-- The components of `Collage.unit adj` at the objects of `C` are identities. -/
lemma whiskerLeft_inr_unit : Functor.whiskerLeft (inr G) (unit adj) = 𝟙 (inr G) := by
  ext c
  rfl

end Collage

end InfinityCat
