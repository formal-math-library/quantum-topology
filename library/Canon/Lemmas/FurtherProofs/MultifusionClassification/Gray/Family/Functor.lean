/-
The finite families of objects as a functor on linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Family.Products
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# The functor of finite families

* `FurtherProofs.GrayCategories.Family.functor`: linear Gray categories of finite families, as a
  functor on linear Gray categories.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace Family

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f) {X Y Z : Family B}

/-- The family of the images of the members of a family. -/
abbrev image (f : B → C) (X : Family B) : Family C := ⟨X.card, fun s => f (X.obj s)⟩

namespace Hom

/-- The image of a matrix of 1-morphisms under a strict 2-functor. -/
abbrev image (F : Hom X Y) : Hom (Family.image f X) (Family.image f Y) where
  place := F.place
  entry h := (Φ.map _ _).obj (F.entry h)
  row := F.row
  column := F.column

/-- The image of the identity of a family. -/
theorem image_one (X : Family B) : (one X).image Φ = one (Family.image f X) := by
  refine ext_entry (fun _ _ => Iff.rfl) ?_
  rintro s _ rfl _
  exact Φ.map_id _

/-- The image of a composite. -/
theorem image_mul (F : Hom X Y) (G : Hom Y Z) :
    (F.mul G).image Φ = (F.image Φ).mul (G.image Φ) :=
  ext_entry (fun _ _ => Iff.rfl) fun _ _ _ _ => Φ.map_comp _ _

/-- The image of a 2-morphism. -/
abbrev imageMap {F F' : Hom X Y} (θ : F ⟶ F') : F.image Φ ⟶ F'.image Φ := fun p =>
  (Φ.map _ _).map (θ ⟨p.src, p.tgt, p.left, p.right⟩)

/-- Images respect composition of 2-morphisms. -/
theorem imageMap_comp {F F' F'' : Hom X Y} (θ : F ⟶ F') (κ : F' ⟶ F'') :
    imageMap Φ (θ ≫ κ) = imageMap Φ θ ≫ imageMap Φ κ := by
  funext p
  have := (Φ.linear (X.obj p.src) (Y.obj p.tgt)).1
  by_cases h : F'.place p.src p.tgt
  · rw [comp_apply (imageMap Φ θ) (imageMap Φ κ) p.left h p.right, imageMap,
      comp_apply θ κ p.left h p.right, CategoryTheory.Functor.map_comp]
  · rw [comp_apply_of_not (imageMap Φ θ) (imageMap Φ κ) h, imageMap, comp_apply_of_not θ κ h,
      CategoryTheory.Functor.map_zero]

/-- The image of a whiskering on the left. -/
theorem imageMap_left (F : Hom X Y) {G G' : Hom Y Z} (κ : G ⟶ G') :
    imageMap Φ (left F κ) ≍ left (F.image Φ) (imageMap Φ κ) := by
  refine heq_of_cell (image_mul Φ F G) (image_mul Φ F G') ?_
  rintro s u ⟨t, h, q⟩ ⟨t', h', q'⟩ p p'
  obtain rfl := F.row h h'
  refine (cell_map_congr Φ ((cell_left κ h q q' _ _).trans ?_)).trans
    ((cell_map_horiz Φ (𝟙 (F.entry h)) (κ ⟨t, u, q, q'⟩)).trans ?_)
  · exact cell_horiz _ _
  · rw [cell_left (F := F.image Φ) (imageMap Φ κ) h q q', CategoryTheory.Functor.map_id]

/-- The image of a whiskering on the right. -/
theorem imageMap_right {F F' : Hom X Y} (θ : F ⟶ F') (G : Hom Y Z) :
    imageMap Φ (right θ G) ≍ right (imageMap Φ θ) (G.image Φ) := by
  refine heq_of_cell (image_mul Φ F G) (image_mul Φ F' G) ?_
  rintro s u ⟨t, q, h⟩ ⟨t', q', h'⟩ p p'
  obtain rfl := G.column h h'
  refine (cell_map_congr Φ ((cell_right θ q q' h _ _).trans ?_)).trans
    ((cell_map_horiz Φ (θ ⟨s, t, q, q'⟩) (𝟙 (G.entry h))).trans ?_)
  · exact cell_horiz _ _
  · rw [cell_right (G := G.image Φ) (imageMap Φ θ) q q' h, CategoryTheory.Functor.map_id]

end Hom

/-- The images of 2-morphisms, as a functor. -/
def imageFunctor (X Y : Family B) : Hom X Y ⥤ Hom (image f X) (image f Y) where
  obj := Hom.image Φ
  map := Hom.imageMap Φ
  map_id _ := funext fun _ => CategoryTheory.Functor.map_id _ _
  map_comp := Hom.imageMap_comp Φ

/-- The images of 2-morphisms are linear. -/
theorem imageFunctor_linear (X Y : Family B) :
    (imageFunctor Φ X Y).Additive ∧ (imageFunctor Φ X Y).Linear k := by
  have h (s : Fin X.card) (t : Fin Y.card) := (Φ.linear (X.obj s) (Y.obj t)).1
  have h' (s : Fin X.card) (t : Fin Y.card) := (Φ.linear (X.obj s) (Y.obj t)).2
  exact ⟨⟨funext fun _ => Functor.map_add _⟩, ⟨fun θ c => funext fun _ => Functor.map_smul _ c _⟩⟩

/-- The strict 2-functor of finite families. -/
noncomputable def twoFun : LinearTwoFun (core B).toTwoCat (core C).toTwoCat (image f) :=
  mkTwoFun _ (imageFunctor Φ) (imageFunctor_linear Φ) (Hom.image_one Φ) (Hom.image_mul Φ)
    (fun F _ _ κ => Hom.imageMap_left Φ F κ) (Hom.imageMap_right Φ)

end

variable {ι ι' : Type} {D : GrayBox.{w, u} k ι} {E : GrayBox.{w, u} k ι'} {f : ι → ι'}

section

variable (Φ : GrayBox.Hom D E f) {i j l : ι} {X X' X'' : Family (D.hom i j)}
  {Y Y' Y'' : Family (D.hom j l)}

/-- Strict functors preserve products of families. -/
theorem image_tensor (X : Family (D.hom i j)) (Y : Family (D.hom j l)) :
    image (Φ.obj i l) (tensor X Y) = tensor (D := E) (image (Φ.obj i j) X) (image (Φ.obj j l) Y) :=
  ext_obj rfl fun c c' h => by
    obtain rfl := Fin.ext h
    exact Φ.obj_tensor _ _

namespace Hom

/-- Strict functors preserve products of matrices. -/
theorem image_box (F : Hom X X') (G : Hom Y Y') :
    (box F G).image (Φ.fn i l) ≍ box (D := E) (F.image (Φ.fn i j)) (G.image (Φ.fn j l)) := by
  refine heq_of_entry (image_tensor Φ _ _) (image_tensor Φ _ _) ?_ ?_
  · intro c c' s s' h h'
    obtain rfl := Fin.ext h
    obtain rfl := Fin.ext h'
    rfl
  · intro c c' s s' p q h h'
    obtain rfl := Fin.ext h
    obtain rfl := Fin.ext h'
    exact Φ.arr_box _ _

/-- Strict functors preserve the comparison. -/
theorem total_image_boxComp (F : Hom X X') (G : Hom Y Y') (F' : Hom X' X'') (G' : Hom Y' Y'') :
    (core (E.hom (f i) (f l))).total (imageMap (Φ.fn i l) (boxComp F G F' G').hom) =
      (core (E.hom (f i) (f l))).total (boxComp (D := E) (F.image (Φ.fn i j))
        (G.image (Φ.fn j l)) (F'.image (Φ.fn i j)) (G'.image (Φ.fn j l))).hom := by
  refine total_eq (image_tensor Φ X Y) (image_tensor Φ X'' Y'')
    ((heq_of_eq (image_mul _ _ _)).trans (mul_heq (image_tensor Φ X Y) (image_tensor Φ X' Y')
      (image_tensor Φ X'' Y'') (image_box Φ F G) (image_box Φ F' G')))
    ((image_box Φ _ _).trans (heq_of_eq (congrArg₂ (box (D := E)) (image_mul _ _ _)
      (image_mul _ _ _)))) ?_
  rintro c c₂ s s₂ ⟨c₁, ⟨h, q⟩, ⟨h', q'⟩⟩ p p' p'' e e₂
  obtain rfl := Fin.ext e
  obtain rfl := Fin.ext e₂
  refine (cell_map_congr (Φ.fn i l) (cell_boxComp h q h' q' _ _)).trans ((Φ.comp _ _ _ _).trans ?_)
  exact (cell_boxComp (D := E) (F := F.image (Φ.fn i j)) (G := G.image (Φ.fn j l))
    (F' := F'.image (Φ.fn i j)) (G' := G'.image (Φ.fn j l)) h q h' q' _ _).symm

end Hom

/-- The strict functor of finite families, in terms of products. -/
noncomputable def boxHom : GrayBox.Hom (grayCore D).toGrayBox (grayCore E).toGrayBox f where
  obj i j := image (Φ.obj i j)
  fn i j := twoFun (Φ.fn i j)
  obj_unit i := congrArg single (Φ.obj_unit i)
  map α β := TwoCatCore.cell_of_total (total_eq (image_tensor Φ _ _) (image_tensor Φ _ _)
    (Hom.image_box Φ _ _) (Hom.image_box Φ _ _) fun c c' s s' p q p' q' h h' => by
      obtain rfl := Fin.ext h
      obtain rfl := Fin.ext h'
      exact Φ.map _ _)
  comp F G F' G' := TwoCatCore.cell_of_total (Hom.total_image_boxComp Φ F G F' G')

end

/-- The linear Gray categories of finite families, as a functor. -/
noncomputable def functor : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι where
  obj D := (grayCore (toBox D)).toGrayBox.toGrayCat
  map Φ := (boxHom (GrayCategories.boxHom Φ)).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

end Family

end FurtherProofs.GrayCategories
