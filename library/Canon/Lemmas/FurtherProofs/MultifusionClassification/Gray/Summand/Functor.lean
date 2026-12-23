/-
The summands of objects and 1-morphisms as a functor on linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Products

/-!
# The functor of summands

* `FurtherProofs.GrayCategories.Summand.functor`: linear Gray categories of summands, as a functor
  on linear Gray categories.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace Summand

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f)

/-- The image of a summand of an object under a strict 2-functor. -/
abbrev image (P : Summand B) : Summand C where
  obj := f P.obj
  one := (Φ.map _ _).obj P.one
  one_eq := by rw [P.one_eq, Φ.map_id]
  idem := (Φ.map _ _).map P.idem
  idem_comp := by rw [← Functor.map_comp, P.idem_comp]

/-- The image of an object, as a summand of itself. -/
theorem image_whole (x : B) : image Φ (whole x) = whole (f x) :=
  ext_cell (by
    change cell ((Φ.map x x).map (𝟙 (𝟙 x))) = cell (𝟙 (𝟙 (f x)))
    rw [CategoryTheory.Functor.map_id, Φ.map_id])

/-- The image of a summand of a 1-morphism under a strict 2-functor. -/
abbrev Hom.image {P Q : Summand B} (F : Hom P Q) : Hom (Summand.image Φ P) (Summand.image Φ Q) where
  obj := (Φ.map _ _).obj F.obj
  idem := (Φ.map _ _).map F.idem
  idem_comp := by rw [← Functor.map_comp, F.idem_comp]
  left := (cell_map_horiz Φ _ _).symm.trans
    (cell_map_congr Φ ((cell_horiz _ _).symm.trans F.left))
  right := (cell_map_horiz Φ _ _).symm.trans
    (cell_map_congr Φ ((cell_horiz _ _).symm.trans F.right))

/-- The images of 2-morphisms. -/
def imageFunctor (P Q : Summand B) : Hom P Q ⥤ Hom (image Φ P) (image Φ Q) where
  obj := Hom.image Φ
  map θ := ⟨(Φ.map _ _).map θ.1, by rw [← Functor.map_comp, θ.2.1],
    by rw [← Functor.map_comp, θ.2.2]⟩
  map_id _ := rfl
  map_comp θ κ := Subtype.ext (Functor.map_comp _ θ.1 κ.1)

/-- The images of 2-morphisms are linear. -/
theorem imageFunctor_linear (P Q : Summand B) :
    (imageFunctor Φ P Q).Additive ∧ (imageFunctor Φ P Q).Linear k := by
  have := (Φ.linear P.obj Q.obj).1
  have := (Φ.linear P.obj Q.obj).2
  exact ⟨⟨Subtype.ext (Functor.map_add _)⟩, ⟨fun θ c => Subtype.ext (Functor.map_smul _ c θ.1)⟩⟩

/-- The image of a composite. -/
theorem Hom.image_comp {P Q R : Summand B} (F : Hom P Q) (G : Hom Q R) :
    (F.comp G).image Φ = (F.image Φ).comp (G.image Φ) :=
  Hom.ext_cell ((cell_map_horiz Φ F.idem G.idem).trans
    (Hom.cell_comp_idem (F.image Φ) (G.image Φ)).symm)

/-- The image of a horizontal composite. -/
theorem imageFunctor_horiz {P Q R : Summand B} {F F' : Hom P Q} {G G' : Hom Q R} (θ : F ⟶ F')
    (κ : G ⟶ G') : (imageFunctor Φ P R).map (Hom.horiz θ κ) ≍
      Hom.horiz ((imageFunctor Φ P Q).map θ) ((imageFunctor Φ Q R).map κ) :=
  Hom.heq_of_cell (Hom.image_comp Φ F G) (Hom.image_comp Φ F' G')
    ((cell_map_horiz Φ θ.1 κ.1).trans (Hom.cell_horiz_val ((imageFunctor Φ P Q).map θ)
      ((imageFunctor Φ Q R).map κ)).symm)

/-- The strict 2-functor of summands. -/
def twoFun : LinearTwoFun (core B).toTwoCat (core C).toTwoCat (image Φ) :=
  mkTwoFun _ (imageFunctor Φ) (imageFunctor_linear Φ) (fun _ => rfl)
    (fun F G => Hom.image_comp Φ F G) (fun F _ _ κ => imageFunctor_horiz Φ (𝟙 F) κ)
    (fun θ G => imageFunctor_horiz Φ θ (𝟙 G))

end

variable {ι ι' : Type} {D : GrayBox.{w, u} k ι} {E : GrayBox.{w, u} k ι'} {f : ι → ι'}

section

variable (Φ : GrayBox.Hom D E f) {i j l : ι} {P P' P'' : Summand (D.hom i j)}
  {Q Q' Q'' : Summand (D.hom j l)}

/-- Strict functors preserve the comparison of summands. -/
theorem total_image_boxComp (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'') :
    (core (E.hom (f i) (f l))).total
        ((imageFunctor (Φ.fn i l) _ _).map (Hom.boxComp F G F' G').hom) =
      (core (E.hom (f i) (f l))).total (Hom.boxComp (D := E) (F.image (Φ.fn i j))
        (G.image (Φ.fn j l)) (F'.image (Φ.fn i j)) (G'.image (Φ.fn j l))).hom := by
  have h : cell (((Φ.fn i l).map _ _).map (Hom.box (F.comp F') (G.comp G')).idem) =
      cell (Hom.box (D := E) ((F.image (Φ.fn i j)).comp (F'.image (Φ.fn i j)))
        ((G.image (Φ.fn j l)).comp (G'.image (Φ.fn j l)))).idem :=
    (Φ.map _ _).trans (E.map_congr
      (congrArg (fun X : Hom _ _ => cell X.idem) (Hom.image_comp (Φ.fn i j) F F'))
      (congrArg (fun X : Hom _ _ => cell X.idem) (Hom.image_comp (Φ.fn j l) G G')))
  refine total_eq (Φ.map _ _) (Φ.map _ _) ?_ h ?_
  · refine (cell_map_horiz (Φ.fn i l) (Hom.box F G).idem (Hom.box F' G').idem).trans ?_
    rw [Φ.map, Φ.map]
    exact cell_horiz _ _
  · refine (congrArg cell (Functor.map_comp _ _ _)).trans ((cell_comp _ _).trans ?_)
    refine (congrArg₂ (· ++ ·) (Φ.comp F.obj G.obj F'.obj G'.obj) h).trans ?_
    exact (Hom.cell_boxComp (D := E) (F.image (Φ.fn i j)) (G.image (Φ.fn j l))
      (F'.image (Φ.fn i j)) (G'.image (Φ.fn j l))).symm

end

/-- The strict functor of summands, in terms of products. -/
def boxHom (Φ : GrayBox.Hom D E f) :
    GrayBox.Hom (grayCore D).toGrayBox (grayCore E).toGrayBox f where
  obj i j := image (Φ.fn i j)
  fn i j := twoFun (Φ.fn i j)
  obj_unit i := (image_whole (Φ.fn i i) (D.unit i)).trans (congrArg whole (Φ.obj_unit i))
  map α β := TwoCatCore.cell_of_total (total_eq (Φ.map _ _) (Φ.map _ _) (Φ.map _ _) (Φ.map _ _)
    (Φ.map α.1 β.1))
  comp F G F' G' := TwoCatCore.cell_of_total (total_image_boxComp Φ F G F' G')

/-- The linear Gray categories of summands, as a functor. -/
def functor : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι where
  obj D := (grayCore (toBox D)).toGrayBox.toGrayCat
  map Φ := (boxHom (GrayCategories.boxHom Φ)).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

end Summand

end FurtherProofs.GrayCategories
