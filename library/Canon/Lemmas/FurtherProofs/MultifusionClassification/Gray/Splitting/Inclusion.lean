/-
The inclusion of a linear Gray category in its splittings.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Functor

/-!
# The inclusion in the splittings

Every object has the trivial monad, and every 1-morphism is a bimodule over trivial monads.

* `FurtherProofs.GrayCategories.Splitting.inclusion`: the inclusion of linear Gray categories in
  their splittings, as a natural transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

namespace Splitting

section

variable {B : LinearTwoCat.{w, u} k} {x y z : B}

/-- Every 2-morphism is a map of free right modules over a trivial monad. -/
theorem isRightLinear_whole {a : B} {p q p' q' : a ⟶ x} (hp : p' = p) (hq : q' = q) (t : p' ⟶ q') :
    (whole x).IsRightLinear p q t := by
  subst hp hq
  rw [IsRightLinear, horiz_arr_id, horiz_arr_id, horiz_arr_id, vert_arr, arr_vert]

/-- Every 2-morphism is a map of free left modules over a trivial monad. -/
theorem isLeftLinear_whole {a : B} {p q p' q' : x ⟶ a} (hp : p' = p) (hq : q' = q) (t : p' ⟶ q') :
    (whole x).IsLeftLinear p q t := by
  subst hp hq
  rw [IsLeftLinear, arr_id_horiz, arr_id_horiz, arr_id_horiz, vert_arr, arr_vert]

/-- A 1-morphism as a bimodule over trivial monads. -/
abbrev Hom.whole (f : x ⟶ y) : Hom (Splitting.whole x) (Splitting.whole y) where
  head := f
  tail := f
  car := f
  car_eq := (Strict.comp_id f).symm
  lft := f
  lft_eq := (Strict.id_comp f).symm
  iso := Iso.refl f
  comm := isLeftLinear_whole rfl rfl _

/-- The 2-morphisms between 1-morphisms of `B`, as maps of bimodules over trivial monads. -/
def wholeFunctor (x y : B) : (x ⟶ y) ⥤ Hom (whole x) (whole y) where
  obj := Hom.whole
  map θ := ⟨θ, isRightLinear_whole rfl rfl θ, isLeftLinear_whole rfl rfl _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion is linear. -/
theorem wholeFunctor_linear (x y : B) :
    (wholeFunctor x y).Additive ∧ (wholeFunctor x y).Linear k :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- The inclusion preserves composites. -/
theorem Hom.whole_comp (f : x ⟶ y) (g : y ⟶ z) : whole (f ≫ g) = (whole f).comp (whole g) :=
  Hom.ext_cell rfl rfl (by
    rw [cell_compIso_hom]
    change arr (f ≫ g) = (arr f * arr g) ++ (arr f * arr g)
    rw [← arr_comp, vert_arr])

variable (B) in
/-- The inclusion of a 2-category in its splittings. -/
def wholeFun : LinearTwoFun B (core B).toTwoCat whole :=
  mkTwoFun _ wholeFunctor wholeFunctor_linear (fun _ => rfl)
    (fun f g => Hom.whole_comp f g)
    (fun f g g' κ => Hom.heq_of_cell (Hom.whole_comp f g) (Hom.whole_comp f g') rfl)
    (fun {_ _ _ f f'} θ g => Hom.heq_of_cell (Hom.whole_comp f g) (Hom.whole_comp f' g) (by
      refine Eq.trans ?_ (Hom.whiskerRight_cell ((wholeFunctor _ _).map θ) (Hom.whole g)).symm
      change cell (θ ▷ g) = (arr f * arr g) ++ ((cell θ * arr g) ++ (arr f' * arr g))
      rw [← arr_comp, ← arr_comp, ← cell_whiskerRight, vert_arr, arr_vert]))

end

section

variable (D : GrayBox.{w, u} k ι) {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l}

/-- The inclusion preserves products of objects. -/
theorem whole_tensor (x : D.hom i j) (y : D.hom j l) :
    whole (D.tensor x y) = tensor D (whole x) (whole y) :=
  ext_cell (by
    change arr (𝟙 (D.tensor x y)) = cell (D.map (𝟙 (𝟙 x)) (𝟙 (𝟙 y)))
    rw [D.map_id, D.box_id]) (by
    change arr (𝟙 (D.tensor x y)) = cell (D.gather (Strict.id_comp _).symm (𝟙 (𝟙 x))
      (Strict.id_comp _).symm (𝟙 (𝟙 y)))
    rw [GrayBox.gather, cell_comp_eqToHom_comp, D.comp_id_left, D.map_id, D.box_id,
      arr_vert_of (by rw [Strict.id_comp, D.box_id])])

/-- The inclusion preserves products of 1-morphisms. -/
theorem Hom.whole_box (f : x ⟶ x') (g : y ⟶ y') :
    whole (D.box f g) ≍ box D (whole f) (whole g) :=
  heq_of_cells (whole_tensor D x y) (whole_tensor D x' y') rfl rfl (by
    change arr (D.box f g) = cell (D.carry (Strict.id_comp _).symm (Strict.comp_id _).symm (𝟙 f)
      (Strict.id_comp _).symm (Strict.comp_id _).symm (𝟙 g))
    have h := cell_inv (e' := Iso.refl _) (D.comp_id_left f g (𝟙 y'))
    rw [GrayBox.carry, cell_comp_casts, D.comp_id_right, h, D.map_id, Iso.refl_inv, Strict.id_comp,
      Strict.comp_id, vert_arr, vert_arr])

/-- The inclusion preserves products of 2-morphisms. -/
theorem total_whole_boxMap {f f' : x ⟶ x'} {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    (core (D.hom i l)).total ((wholeFunctor _ _).map (D.map α β)) =
      (core (D.hom i l)).total (Hom.boxMap D ((wholeFunctor _ _).map α)
        ((wholeFunctor _ _).map β)) :=
  total_eq (whole_tensor D x y) (whole_tensor D x' y') (Hom.whole_box D f g) (Hom.whole_box D f' g')
    (by
      change cell (D.map α β) = cell (D.carry (Strict.comp_id _).symm (Strict.comp_id _).symm α
        (Strict.comp_id _).symm (Strict.comp_id _).symm β)
      have h := cell_inv (e' := Iso.refl _) (D.comp_id_left f' g' (𝟙 y'))
      rw [GrayBox.carry, cell_comp_casts, D.comp_id_left, h, Iso.refl_inv, Strict.comp_id,
        Strict.comp_id, vert_arr, arr_vert])

/-- The inclusion preserves the comparison. -/
theorem total_whole_boxComp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    (core (D.hom i l)).total ((wholeFunctor _ _).map (D.comp f g f' g').hom) =
      (core (D.hom i l)).total
        (Hom.boxComp D (Hom.whole f) (Hom.whole g) (Hom.whole f') (Hom.whole g')).hom := by
  refine total_eq (whole_tensor D _ _) (whole_tensor D _ _) ?_ ?_ ?_
  · refine (heq_of_eq (Hom.whole_comp (D.box f g) (D.box f' g'))).trans ?_
    exact Hom.comp_heq (whole_tensor D _ _) (whole_tensor D _ _) (whole_tensor D _ _)
      (Hom.whole_box D f g) (Hom.whole_box D f' g')
  · rw [← Hom.whole_comp, ← Hom.whole_comp]
    exact Hom.whole_box D (f ≫ f') (g ≫ g')
  · refine Eq.trans ?_ (Hom.cell_boxComp D _ _ _ _).symm
    change cell (D.comp f g f' g').hom = cell (D.comp f g f' g').hom * arr (D.box (𝟙 x'') (𝟙 y''))
    rw [D.box_id, horiz_arr_id]

/-- The inclusion, in terms of products. -/
def wholeHom : GrayBox.Hom D (grayCore D).toGrayBox id where
  obj _ _ := whole
  fn i j := wholeFun (D.hom i j)
  obj_unit _ := rfl
  map α β := TwoCatCore.cell_of_total (total_whole_boxMap D α β)
  comp f g f' g' := TwoCatCore.cell_of_total (total_whole_boxComp D f g f' g')

end

/-- The inclusion commutes with strict 2-functors. -/
theorem total_image_whole {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {x y : B} {f g : x ⟶ y} (θ : f ⟶ g) :
    (core C).total ((wholeFunctor (F x) (F y)).map ((Φ.map x y).map θ)) =
      (core C).total ((imageFunctor Φ (whole x) (whole y)).map ((wholeFunctor x y).map θ)) :=
  total_eq (strictImage_whole Φ x).symm (strictImage_whole Φ y).symm
    (Hom.heq_of_cells (strictImage_whole Φ x).symm (strictImage_whole Φ y).symm rfl rfl
      (congrArg cell (CategoryTheory.Functor.map_id (Φ.map x y) f).symm))
    (Hom.heq_of_cells (strictImage_whole Φ x).symm (strictImage_whole Φ y).symm rfl rfl
      (congrArg cell (CategoryTheory.Functor.map_id (Φ.map x y) g).symm)) rfl

/-- The inclusion of linear Gray categories in their splittings, as a natural transformation. -/
def inclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ functor where
  app D := functorOfBox (wholeHom (toBox D))
  naturality _ _ Φ := functor_ext fun {i j} _ _ _ _ α =>
    TwoCatCore.cell_of_total (total_image_whole (Φ.fn i j) α)

end Splitting

end FurtherProofs.GrayCategories
