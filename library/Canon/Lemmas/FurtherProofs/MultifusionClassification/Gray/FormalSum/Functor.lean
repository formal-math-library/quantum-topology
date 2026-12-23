/-
The formal sums of 1-morphisms as a functor on linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Products
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# The functor of formal sums

* `FurtherProofs.GrayCategories.FormalSum.functor`: linear Gray categories with formal sums of
  1-morphisms, as a functor on linear Gray categories.
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace FormalSum

section

variable {C : Type u} {C' : Type u'} [Category.{v} C] [Preadditive C] [Category.{v'} C']
  [Preadditive C'] (P : C ⥤ C')

/-- The image of a formal sum. -/
abbrev image (X : FormalSum C) : FormalSum C' := ⟨X.size, fun i => P.obj (X.term i)⟩

/-- The functor between formal sums that is given by an additive functor. -/
def mapFunctor [P.Additive] : FormalSum C ⥤ FormalSum C' where
  obj := image P
  map θ i j := P.map (θ i j)
  map_id X := hom_ext fun i j => by
    by_cases h : i = j
    · subst h
      rw [id_apply_self, id_apply_self, P.map_id]
    · rw [id_apply_of_ne (X := X) h, id_apply_of_ne (X := image P X) h, P.map_zero]
  map_comp θ κ := hom_ext fun i l => by
    rw [comp_apply, comp_apply, P.map_sum]
    simp only [P.map_comp]

/-- The image of a monomial matrix is monomial. -/
theorem IsMonomial.map [P.Additive] {X Y : FormalSum C} {θ : X ⟶ Y} {e : Fin X.size → Fin Y.size}
    (h : IsMonomial θ e) : IsMonomial ((mapFunctor P).map θ) e := fun _ _ h' =>
  (congrArg P.map (h h')).trans (P.map_zero _ _)

end

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f) {x y z : B}

/-- The images of matrices of 2-morphisms. -/
def imageFunctor (x y : B) : FormalSum (x ⟶ y) ⥤ FormalSum (f x ⟶ f y) :=
  have := (Φ.linear x y).1
  mapFunctor (Φ.map x y)

/-- The images of matrices are linear. -/
theorem imageFunctor_linear (x y : B) :
    (imageFunctor Φ x y).Additive ∧ (imageFunctor Φ x y).Linear k := by
  have := (Φ.linear x y).1
  have := (Φ.linear x y).2
  exact ⟨⟨hom_ext fun _ _ => Functor.map_add _⟩,
    ⟨fun θ c => hom_ext fun i j => Functor.map_smul _ c (θ i j)⟩⟩

/-- The image of a composite. -/
theorem image_prod (F : FormalSum (x ⟶ y)) (G : FormalSum (y ⟶ z)) :
    image (Φ.map x z) ((horiz _ _ _).prod F G) =
      (horiz _ _ _).prod (image (Φ.map x y) F) (image (Φ.map y z) G) :=
  congrArg (mk _) (funext fun _ => Φ.map_comp _ _)

/-- The image of a horizontal composite. -/
theorem imageFunctor_horiz {F F' : FormalSum (x ⟶ y)} {G G' : FormalSum (y ⟶ z)} (θ : F ⟶ F')
    (κ : G ⟶ G') : (imageFunctor Φ x z).map ((horiz _ _ _).prodMap θ κ) ≍
      (horiz _ _ _).prodMap ((imageFunctor Φ x y).map θ) ((imageFunctor Φ y z).map κ) :=
  heq_of_entry (image_prod Φ F G) (image_prod Φ F' G') fun i i' j j' h h' => by
    obtain rfl := Fin.ext h
    obtain rfl := Fin.ext h'
    exact (cell_map_horiz Φ _ _).trans (cell_horiz _ _)

/-- The image of a whiskering on the left. -/
theorem imageFunctor_left (F : FormalSum (x ⟶ y)) {G G' : FormalSum (y ⟶ z)} (κ : G ⟶ G') :
    (imageFunctor Φ x z).map ((horiz _ _ _).prodMap (𝟙 F) κ) ≍
      (horiz _ _ _).prodMap (𝟙 (image (Φ.map x y) F)) ((imageFunctor Φ y z).map κ) := by
  have h := imageFunctor_horiz Φ (𝟙 F) κ
  rwa [CategoryTheory.Functor.map_id] at h

/-- The image of a whiskering on the right. -/
theorem imageFunctor_right {F F' : FormalSum (x ⟶ y)} (θ : F ⟶ F') (G : FormalSum (y ⟶ z)) :
    (imageFunctor Φ x z).map ((horiz _ _ _).prodMap θ (𝟙 G)) ≍
      (horiz _ _ _).prodMap ((imageFunctor Φ x y).map θ) (𝟙 (image (Φ.map y z) G)) := by
  have h := imageFunctor_horiz Φ θ (𝟙 G)
  rwa [CategoryTheory.Functor.map_id] at h

/-- The strict 2-functor of formal sums. -/
def twoFun : LinearTwoFun (core B).toTwoCat (core C).toTwoCat f :=
  mkTwoFun _ (imageFunctor Φ) (imageFunctor_linear Φ)
    (fun x => congrArg (mk _) (funext fun _ => Φ.map_id x)) (fun F G => image_prod Φ F G)
    (fun F _ _ κ => imageFunctor_left Φ F κ) (fun θ G => imageFunctor_right Φ θ G)

end

variable {ι ι' : Type} {D : GrayBox.{w, u} k ι} {E : GrayBox.{w, u} k ι'} {f : ι → ι'}

section

variable (Φ : GrayBox.Hom D E f) {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l}

/-- The image of a product of 1-morphisms. -/
theorem arr_map_box (p : x ⟶ x') (q : y ⟶ y') : arr (((Φ.fn i l).map _ _).obj (D.box p q)) =
    arr (E.box (((Φ.fn i j).map _ _).obj p) (((Φ.fn j l).map _ _).obj q)) := by
  have h := Φ.map (𝟙 p) (𝟙 q)
  rwa [D.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, E.map_id] at h

/-- The image of a product. -/
theorem image_box (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y')) :
    image ((Φ.fn i l).map _ _) ((box _ _ _ _).prod F G) ≍
      (box _ _ _ _).prod (image ((Φ.fn i j).map _ _) F) (image ((Φ.fn j l).map _ _) G) :=
  heq_of_term (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) rfl fun i i' h => by
    obtain rfl := Fin.ext h
    exact arr_map_box Φ _ _

/-- The image of a product of matrices. -/
theorem total_image_map {F F' : FormalSum (x ⟶ x')} {G G' : FormalSum (y ⟶ y')} (α : F ⟶ F')
    (β : G ⟶ G') : total ((imageFunctor (Φ.fn i l) _ _).map ((box _ _ _ _).prodMap α β)) =
      total ((box _ _ _ _).prodMap ((imageFunctor (Φ.fn i j) _ _).map α)
        ((imageFunctor (Φ.fn j l) _ _).map β)) :=
  total_eq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (image_box Φ F G) (image_box Φ F' G')
    fun _ _ _ _ h h' => by
      obtain rfl := Fin.ext h
      obtain rfl := Fin.ext h'
      exact Φ.map _ _

/-- The image of the comparison. -/
theorem total_image_boxComp (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y'))
    (F' : FormalSum (x' ⟶ x'')) (G' : FormalSum (y' ⟶ y'')) :
    total ((imageFunctor (Φ.fn i l) _ _).map (boxComp F G F' G').hom) =
      total (boxComp (D := E) (image ((Φ.fn i j).map _ _) F) (image ((Φ.fn j l).map _ _) G)
        (image ((Φ.fn i j).map _ _) F') (image ((Φ.fn j l).map _ _) G')).hom := by
  have := ((Φ.fn i l).linear (D.tensor x y) (D.tensor x'' y'')).1
  refine IsMonomial.total_eq ((isMonomial_boxComp F G F' G').map _) (isMonomial_boxComp _ _ _ _)
    (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) ?_ ?_ fun c c' h => ?_
  · exact (heq_of_eq (image_prod (Φ.fn i l) _ _)).trans (prod_heq (Φ.obj_tensor _ _)
      (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (image_box Φ F G) (image_box Φ F' G'))
  · exact (image_box Φ _ _).trans (heq_of_eq (congrArg₂ (box _ _ _ _).prod
      (image_prod (Φ.fn i j) F F') (image_prod (Φ.fn j l) G G')))
  · obtain rfl := Fin.ext h
    exact ⟨rfl, (cell_map_congr (Φ.fn i l) (cell_boxComp c rfl rfl rfl rfl)).trans
      ((Φ.comp _ _ _ _).trans (cell_boxComp (F := image _ F) (G := image _ G) (F' := image _ F')
        (G' := image _ G') c rfl rfl rfl rfl).symm)⟩

end

/-- The strict functor of formal sums, in terms of products. -/
def boxHom (Φ : GrayBox.Hom D E f) :
    GrayBox.Hom (grayCore D).toGrayBox (grayCore E).toGrayBox f where
  obj := Φ.obj
  fn i j := twoFun (Φ.fn i j)
  obj_unit := Φ.obj_unit
  map α β := TwoCatCore.cell_of_total (total_image_map Φ α β)
  comp F G F' G' := TwoCatCore.cell_of_total (total_image_boxComp Φ F G F' G')

/-- The linear Gray categories with formal sums of 1-morphisms, as a functor. -/
def functor : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι where
  obj D := (grayCore (toBox D)).toGrayBox.toGrayCat
  map Φ := (boxHom (GrayCategories.boxHom Φ)).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

end FormalSum

end FurtherProofs.GrayCategories
