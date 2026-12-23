import Canon.Lemmas.HigherCat.Nerve
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Thin
import Mathlib.Order.Fin.Basic

/-!
# A subcategory and a category, at two times

For objects `O` and morphisms `W` of a category `B`, containing the identities and closed under
composition, `Stage O W` has the objects of `O` at time `0` and all objects at time `1`; between
objects at time `0` its morphisms are those in `W`, to time `1` all morphisms of `B`.  It retracts
onto `B` by forgetting the time, and the identity maps naturally to the retraction followed by
time `1`.  Relative Kan extensions along the inclusion of the subcategory at time `0` are the
ordinary relative Kan extensions along this full subcategory.

## Main definitions

* `InfinityCat.SectionKan.Stage`: the category, with `Stage.proj`, `Stage.top` and `Stage.toTop`.
* `InfinityCat.SectionKan.Stage.IsBottom`, `InfinityCat.SectionKan.Stage.Bottom`: the part at time `0`.
-/

universe v u

open CategoryTheory

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{v} B]

/-- The objects of the two times. -/
@[ext]
structure Stage (O : B → Prop) (W : MorphismProperty B) : Type u where
  /-- The object of the category. -/
  obj : B
  /-- The time. -/
  time : Fin 2
  mem : time = 0 → O obj

namespace Stage

variable {O : B → Prop} {W : MorphismProperty B} [W.IsMultiplicative]

instance category : Category.{v} (Stage O W) where
  Hom a b := { f : a.obj ⟶ b.obj // a.time ≤ b.time ∧ (b.time = 0 → W f) }
  id _ := ⟨𝟙 _, le_rfl, fun _ ↦ W.id_mem _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.1.trans g.2.1, fun h ↦
    W.comp_mem _ _ (f.2.2 (le_antisymm (g.2.1.trans h.le) (Fin.zero_le _))) (g.2.2 h)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

theorem hom_ext {a b : Stage O W} {f g : a ⟶ b} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- An arrow into time `0` starts at time `0`. -/
theorem time_eq_zero {a b : Stage O W} (f : a ⟶ b) (h : b.time = 0) : a.time = 0 :=
  le_antisymm (f.2.1.trans h.le) (Fin.zero_le _)

variable (O W)

/-- The retraction, which forgets the time. -/
@[simps]
def proj : Stage O W ⥤ B where
  obj a := a.obj
  map f := f.1

/-- The category at time `1`. -/
@[simps]
def top : B ⥤ Stage O W where
  obj b := ⟨b, 1, fun h ↦ absurd h (by decide)⟩
  map f := ⟨f, le_rfl, fun h ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)⟩

theorem top_proj : top O W ⋙ proj O W = 𝟭 B := rfl

/-- The natural map to time `1`. -/
@[simps]
def toTop : 𝟭 (Stage O W) ⟶ proj O W ⋙ top O W where
  app a := ⟨𝟙 a.obj, Fin.le_last a.time, fun h ↦ absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The objects at time `0`. -/
def IsBottom : ObjectProperty (Stage O W) := fun a ↦ a.time = 0

/-- The subcategory, as the part at time `0`. -/
abbrev Bottom : Type u := (IsBottom O W).FullSubcategory

/-- The inclusion of the part at time `0`. -/
abbrev bottom : Bottom O W ⥤ Stage O W := (IsBottom O W).ι

open MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat in
/-- The homotopy to time `1` is constant under the retraction. -/
theorem toTop_comp_proj :
    nerveHomotopyMap (toTop O W) ≫ nerveMap (proj O W) =
      fst (nerve (Stage O W)) (Δ[1] : SSet.{max u v}) ≫ nerveMap (proj O W) := by
  have e : natTransCylinder (toTop O W) ⋙ proj O W = CategoryTheory.Prod.snd _ _ ⋙ proj O W := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
    · obtain ⟨i, a⟩ := x
      fin_cases i <;> rfl
    · obtain ⟨i, a⟩ := x
      obtain ⟨i', a'⟩ := y
      obtain ⟨g, f⟩ := f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases i <;> fin_cases i'
      · exact heq_of_eq (Category.id_comp _)
      · exact heq_of_eq (Category.id_comp _)
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact heq_of_eq (Category.id_comp _)
  ext d x
  exact congrArg ((Functor.prod'
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor x.1) ⋙ ·) e

open MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat in
/-- The homotopy to time `1` is constant at time `1`. -/
theorem top_toTop :
    nerveMap (top O W) ▷ (Δ[1] : SSet.{max u v}) ≫ nerveHomotopyMap (toTop O W) =
      fst _ _ ≫ nerveMap (top O W) := by
  have e : (𝟭 (Fin 2)).prod (top O W) ⋙ natTransCylinder (toTop O W) =
      CategoryTheory.Prod.snd _ _ ⋙ top O W := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
    · obtain ⟨i, a⟩ := x
      fin_cases i <;> rfl
    · obtain ⟨i, a⟩ := x
      obtain ⟨i', a'⟩ := y
      obtain ⟨g, f⟩ := f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases i <;> fin_cases i'
      · exact heq_of_eq (Category.id_comp _)
      · exact heq_of_eq (Category.id_comp _)
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact heq_of_eq (Category.id_comp _)
  ext d x
  exact congrArg ((Functor.prod'
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor x.1) ⋙ ·) e

variable {O W}

/-- The map from time `0` at an object to time `1` is the identity underneath. -/
theorem toTop_app_top (b : B) : (toTop O W).app ((top O W).obj b) = 𝟙 _ := rfl

end Stage

end InfinityCat.SectionKan
