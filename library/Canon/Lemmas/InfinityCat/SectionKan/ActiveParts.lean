import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Active parts of the objects over an object

Let `W` be a class of maps of a category `B` and `act` another one, such that every map into an
object factors universally as a map in `W` followed by a map in `act`: the arrows in `W` over the
target from the source to an object whose map is in `act` are those out of the factorisation.
Then the objects over `b`, with the maps in `W` as arrows, have those whose map is in `act` as a
reflective full subcategory.  A family of maps `ρ j : b ⟶ c` splits it into a family of the
active parts over `c`.  For inert and active maps of pointed finite sets and of the simplex
category this computes the diagrams of the free algebras (Lurie, *Higher algebra*, 3.1.3).

## Main definitions

* `InfinityCat.ActiveParts.Below`, `InfinityCat.ActiveParts.Active`: the two categories over `b`.
* `InfinityCat.ActiveParts.Factor`: a universal factorisation of a map.
* `InfinityCat.ActiveParts.reflector`, `InfinityCat.ActiveParts.reflectorAdjunction`.
* `InfinityCat.ActiveParts.split`: the active parts over the images of `b`.
-/

universe v u

open CategoryTheory

namespace InfinityCat.ActiveParts

variable {B : Type u} [Category.{v} B] (W : MorphismProperty B) [W.IsMultiplicative]
  (act : MorphismProperty B)

/-- The objects over `b`, with the maps in `W` over `b` as arrows. -/
abbrev Below (b : B) : Type (max u v) :=
  CostructuredArrow (wideSubcategoryInclusion W) b

variable {W} in
/-- An object over `b`. -/
abbrev Below.mk {a b : B} (f : a ⟶ b) : Below W b :=
  CostructuredArrow.mk (Y := (⟨a⟩ : WideSubcategory W)) f

variable {W} in
/-- An arrow over `b`. -/
abbrev Below.homMk {b : B} {A A' : Below W b} (g : A.left.obj ⟶ A'.left.obj) (hg : W g)
    (h : g ≫ A'.hom = A.hom) : A ⟶ A' :=
  CostructuredArrow.homMk ⟨g, hg⟩ h

variable {W} in
/-- Arrows over `b` are equal if their maps are. -/
theorem Below.hom_ext {b : B} {A A' : Below W b} {f g : A ⟶ A'}
    (h : f.left.hom = g.left.hom) : f = g :=
  CostructuredArrow.hom_ext _ _ (WideSubcategory.hom_ext _ h)

/-- The objects over `b` whose map is in `act`. -/
def isActive (b : B) : ObjectProperty (Below W b) := fun A ↦ act A.hom

/-- The objects over `b` whose map is in `act`, with the maps in `W` over `b` as arrows. -/
abbrev Active (b : B) : Type (max u v) := (isActive W act b).FullSubcategory

/-- A universal factorisation of a map into one in `W` and one in `act`. -/
structure Factor {a b : B} (f : a ⟶ b) where
  /-- The middle object. -/
  mid : B
  /-- The first map. -/
  toMid : a ⟶ mid
  /-- The second map. -/
  hom : mid ⟶ b
  mem_toMid : W toMid
  mem_hom : act hom
  fac : toMid ≫ hom = f
  /-- An arrow to an object whose map is in `act` goes on from the middle. -/
  existsUnique_lift : ∀ {c : B} (g : a ⟶ c) (h : c ⟶ b), W g → act h → g ≫ h = f →
    ∃! k : mid ⟶ c, W k ∧ toMid ≫ k = g ∧ k ≫ h = hom

variable {W act} (F : ∀ {a b : B} (f : a ⟶ b), Factor W act f) {b : B}

/-- The reflection of an object over `b`. -/
def reflectObj (A : Below W b) : Active W act b :=
  ⟨.mk (F A.hom).hom, (F A.hom).mem_hom⟩

/-- The map to the reflection. -/
def unit (A : Below W b) : A ⟶ (reflectObj F A).obj :=
  Below.homMk (F A.hom).toMid (F A.hom).mem_toMid (F A.hom).fac

/-- An arrow to an active object factors uniquely through the reflection. -/
theorem existsUnique_unit_comp {A : Below W b} {A' : Active W act b} (g : A ⟶ A'.obj) :
    ∃! k : reflectObj F A ⟶ A', unit F A ≫ k.hom = g := by
  obtain ⟨k, ⟨hk, hk₁, hk₂⟩, hu⟩ :=
    (F A.hom).existsUnique_lift g.left.hom A'.obj.hom g.left.property A'.property
      (CostructuredArrow.w g)
  refine ⟨ObjectProperty.homMk (Below.homMk k hk hk₂), Below.hom_ext hk₁, fun t ht ↦ ?_⟩
  exact ObjectProperty.hom_ext _ (Below.hom_ext (hu _ ⟨t.hom.left.property,
    congrArg (fun s : A ⟶ A'.obj ↦ s.left.hom) ht, CostructuredArrow.w t.hom⟩))

/-- Arrows out of the reflection are determined by their composites with the unit. -/
theorem reflect_hom_ext {A : Below W b} {A' : Active W act b} {k k' : reflectObj F A ⟶ A'}
    (h : unit F A ≫ k.hom = unit F A ≫ k'.hom) : k = k' :=
  (existsUnique_unit_comp F (unit F A ≫ k'.hom)).unique h rfl

/-- The arrow out of the reflection given by an arrow to an active object. -/
noncomputable def desc {A : Below W b} {A' : Active W act b} (g : A ⟶ A'.obj) :
    reflectObj F A ⟶ A' :=
  (existsUnique_unit_comp F g).exists.choose

@[reassoc (attr := simp)]
theorem unit_desc {A : Below W b} {A' : Active W act b} (g : A ⟶ A'.obj) :
    unit F A ≫ (desc F g).hom = g :=
  (existsUnique_unit_comp F g).exists.choose_spec

variable (b) in
/-- The reflector. -/
@[simps]
noncomputable def reflector : Below W b ⥤ Active W act b where
  obj := reflectObj F
  map {A A'} g := desc F (g ≫ unit F A')
  map_id A := reflect_hom_ext F (by simp)
  map_comp g g' := reflect_hom_ext F (by simp)

variable (b) in
/-- The reflector is left adjoint to the inclusion of the active objects. -/
noncomputable def reflectorAdjunction : reflector F b ⊣ (isActive W act b).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A A' ↦
        { toFun := fun k ↦ unit F A ≫ k.hom
          invFun := fun g ↦ desc F g
          left_inv := fun k ↦ reflect_hom_ext F (unit_desc F _)
          right_inv := fun g ↦ unit_desc F g }
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ reflect_hom_ext F (by
        change unit F X' ≫ (desc F (f ≫ g)).hom =
          unit F X' ≫ ((desc F (f ≫ unit F X)).hom ≫ (desc F g).hom)
        exact (unit_desc F _).trans ((congrArg (f ≫ ·) (unit_desc F g).symm).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (unit_desc F (f ≫ unit F X)).symm)).trans (Category.assoc _ _ _))))
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        change unit F X ≫ (f.hom ≫ g.hom) = (unit F X ≫ f.hom) ≫ g.hom
        exact (Category.assoc _ _ _).symm }

variable {ι : Type*} {c : B}

/-- An object over `b` composed with `ρ : b ⟶ c`. -/
abbrev pushMap (ρ : b ⟶ c) : Below W b ⥤ Below W c :=
  CostructuredArrow.map ρ

/-- The active parts of an active object over the images of `b`. -/
noncomputable def split (ρ : ι → (b ⟶ c)) : Active W act b ⥤ (ι → Active W act c) :=
  Functor.pi' fun j ↦ (isActive W act b).ι ⋙ pushMap (ρ j) ⋙ reflector F c

/-- The map from an active object to its part at `j`. -/
abbrev part (ρ : ι → (b ⟶ c)) (A : Active W act b) (j : ι) :
    A.obj.left.obj ⟶ ((split F ρ).obj A j).obj.left.obj :=
  (unit F ((pushMap (ρ j)).obj A.obj)).left.hom

/-- The map to a part followed by its map is the map of the object followed by `ρ j`. -/
theorem part_comp_hom (ρ : ι → (b ⟶ c)) (A : Active W act b) (j : ι) :
    part F ρ A j ≫ ((split F ρ).obj A j).obj.hom = A.obj.hom ≫ ρ j :=
  (F (A.obj.hom ≫ ρ j)).fac

/-- The maps to the parts are natural. -/
theorem part_naturality (ρ : ι → (b ⟶ c)) {A A' : Active W act b} (g : A ⟶ A') (j : ι) :
    part F ρ A j ≫ ((split F ρ).map g j).hom.left.hom = g.hom.left.hom ≫ part F ρ A' j :=
  congrArg (fun s : (pushMap (ρ j)).obj A.obj ⟶ _ ↦ s.left.hom)
    (unit_desc F ((pushMap (ρ j)).map g.hom ≫ unit F ((pushMap (ρ j)).obj A'.obj)))

/-- The splitting is faithful if maps to an active object are determined by the parts. -/
theorem faithful_split (ρ : ι → (b ⟶ c))
    (hext : ∀ (A : Active W act b) {a : B} (g g' : a ⟶ A.obj.left.obj),
      g ≫ A.obj.hom = g' ≫ A.obj.hom → (∀ j, g ≫ part F ρ A j = g' ≫ part F ρ A j) → g = g') :
    (split F ρ).Faithful where
  map_injective {A A'} g g' h := ObjectProperty.hom_ext _ (Below.hom_ext (hext A' _ _
    ((CostructuredArrow.w g.hom).trans (CostructuredArrow.w g'.hom).symm) fun j ↦ by
      rw [← part_naturality, ← part_naturality, congrFun h j]))

/-- The splitting is full if compatible maps to the parts of an active object come from an arrow
to it. -/
theorem full_split (ρ : ι → (b ⟶ c))
    (hglue : ∀ (A A' : Active W act b) (k : ∀ j, (split F ρ).obj A j ⟶ (split F ρ).obj A' j),
      ∃ g : A.obj.left.obj ⟶ A'.obj.left.obj, W g ∧ g ≫ A'.obj.hom = A.obj.hom ∧
        ∀ j, g ≫ part F ρ A' j = part F ρ A j ≫ (k j).hom.left.hom) :
    (split F ρ).Full where
  map_surjective {A A'} k := by
    obtain ⟨g, hg, hgh, hgk⟩ := hglue A A' k
    refine ⟨ObjectProperty.homMk (Below.homMk g hg hgh), funext fun j ↦ ?_⟩
    refine reflect_hom_ext F (Below.hom_ext ?_)
    exact (part_naturality F ρ _ j).trans (hgk j)

end InfinityCat.ActiveParts
