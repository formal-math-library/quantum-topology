/-
The inclusion of a linear Gray category in its summands.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Functor

/-!
# The inclusion in the summands

Every object and every 1-morphism is a summand of itself.

* `FurtherProofs.GrayCategories.Summand.inclusion`: the inclusion of linear Gray categories in
  their summands, as a natural transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

namespace Summand

section

variable {B : LinearTwoCat.{w, u} k} {x y z : B}

/-- A 1-morphism as a summand of itself. -/
abbrev Hom.whole (f : x ⟶ y) : Hom (Summand.whole x) (Summand.whole y) :=
  ⟨f, 𝟙 f, Category.comp_id _, arr_id_horiz _, horiz_arr_id _⟩

/-- The 2-morphisms between 1-morphisms of `B`, as 2-morphisms of summands. -/
def wholeFunctor (x y : B) : (x ⟶ y) ⥤ Hom (whole x) (whole y) where
  obj := Hom.whole
  map θ := ⟨θ, Category.id_comp _, Category.comp_id _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion is linear. -/
theorem wholeFunctor_linear (x y : B) :
    (wholeFunctor x y).Additive ∧ (wholeFunctor x y).Linear k :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- The inclusion preserves composites. -/
theorem Hom.whole_comp (f : x ⟶ y) (g : y ⟶ z) : whole (f ≫ g) = (whole f).comp (whole g) :=
  Hom.ext_cell ((arr_comp f g).trans (cell_comp_idem (whole f) (whole g)).symm)

/-- The inclusion preserves horizontal composites. -/
theorem wholeFunctor_horiz {f f' : x ⟶ y} {g g' : y ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g') :
    (wholeFunctor x z).map (θ ▷ g ≫ f' ◁ κ) ≍
      Hom.horiz ((wholeFunctor x y).map θ) ((wholeFunctor y z).map κ) :=
  Hom.heq_of_cell (Hom.whole_comp f g) (Hom.whole_comp f' g') rfl

variable (B) in
/-- The inclusion of a 2-category in its summands. -/
def wholeFun : LinearTwoFun B (core B).toTwoCat whole :=
  mkTwoFun _ wholeFunctor wholeFunctor_linear (fun _ => rfl)
    (fun f g => Hom.whole_comp f g)
    (fun f _ _ κ => by
      have h := wholeFunctor_horiz (𝟙 f) κ
      rw [id_whiskerRight, Category.id_comp] at h
      exact h)
    (fun θ g => by
      have h := wholeFunctor_horiz θ (𝟙 g)
      rw [whiskerLeft_id, Category.comp_id] at h
      exact h)

end

section

variable (D : GrayBox.{w, u} k ι) {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l}

/-- The inclusion preserves products of objects. -/
theorem whole_tensor (x : D.hom i j) (y : D.hom j l) :
    cell (whole (D.tensor x y)).idem = cell (tensor (whole x) (whole y)).idem :=
  (congrArg (fun t => arr t) (D.box_id x y)).symm.trans (D.arr_box _ _)

/-- The inclusion preserves products of composites. -/
theorem whole_box (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    arr (D.box (f ≫ f') (g ≫ g')) =
      cell (Hom.box ((Hom.whole f).comp (Hom.whole f')) ((Hom.whole g).comp (Hom.whole g'))).idem :=
  (D.arr_box _ _).trans (D.map_congr
    (congrArg (fun X : Hom _ _ => cell X.idem) (Hom.whole_comp f f'))
    (congrArg (fun X : Hom _ _ => cell X.idem) (Hom.whole_comp g g')))

/-- The inclusion preserves the comparison. -/
theorem total_whole_boxComp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    (core (D.hom i l)).total ((wholeFunctor _ _).map (D.comp f g f' g').hom) =
      (core (D.hom i l)).total
        (Hom.boxComp (Hom.whole f) (Hom.whole g) (Hom.whole f') (Hom.whole g')).hom := by
  refine total_eq (whole_tensor D _ _) (whole_tensor D _ _) ?_ (whole_box D f g f' g') ?_
  · refine (arr_comp _ _).trans ((congrArg₂ (· * ·) (D.arr_box f g) (D.arr_box f' g')).trans ?_)
    exact (Hom.cell_comp_idem (Hom.box (Hom.whole f) (Hom.whole g))
      (Hom.box (Hom.whole f') (Hom.whole g'))).symm
  · refine Eq.trans ?_ (Hom.cell_boxComp _ _ _ _).symm
    rw [← whole_box, vert_arr]
    rfl

/-- The inclusion, in terms of products. -/
def wholeHom : GrayBox.Hom D (grayCore D).toGrayBox id where
  obj _ _ := whole
  fn i j := wholeFun (D.hom i j)
  obj_unit _ := rfl
  map _ _ := TwoCatCore.cell_of_total (total_eq (whole_tensor D _ _) (whole_tensor D _ _)
    (D.arr_box _ _) (D.arr_box _ _) rfl)
  comp f g f' g' := TwoCatCore.cell_of_total (total_whole_boxComp D f g f' g')

end

/-- The inclusion commutes with strict 2-functors. -/
theorem total_image_whole {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) :
    (core C).total ((wholeFunctor (F x) (F y)).map ((Φ.map x y).map θ)) =
      (core C).total ((imageFunctor Φ (whole x) (whole y)).map ((wholeFunctor x y).map θ)) :=
  total_eq (congrArg (fun P : Summand C => cell P.idem) (image_whole Φ x).symm)
    (congrArg (fun P : Summand C => cell P.idem) (image_whole Φ y).symm)
    (congrArg cell (CategoryTheory.Functor.map_id (Φ.map x y) f).symm)
    (congrArg cell (CategoryTheory.Functor.map_id (Φ.map x y) g).symm) rfl

/-- The inclusion of linear Gray categories in their summands, as a natural transformation. -/
def inclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ functor where
  app D := functorOfBox (wholeHom (toBox D))
  naturality _ _ Φ := functor_ext fun {i j} _ _ _ _ α =>
    TwoCatCore.cell_of_total (total_image_whole (Φ.fn i j) α)

end Summand

end FurtherProofs.GrayCategories
