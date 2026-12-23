import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.Bicategory.GrayInterchange
import Canon.Lemmas.DefectTQFT.Gray.Builder.Category

/-!
# The whiskerings and interchanges of a linear Gray category

A linear Gray category is a Gray category: its tensor products with a fixed object on either side
are the whiskerings, and its interchange isomorphisms the interchange cells.

## Main definitions

* `HigherFusion.LinearGrayCat.grayData`: the whiskerings and interchanges.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (C : LinearGrayCat.{w, u} k ι)

/-- Interchanges of equal 1-morphisms on the left agree. -/
theorem interchange_congr_left {i j l : ι} {a a' : C.hom i j} {b b' : C.hom j l} {f f' : a ⟶ a'}
    (h : f = f') (g : b ⟶ b') : (C.interchange f g).hom =
      eqToHom (by rw [h]) ≫ (C.interchange f' g).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- Interchanges of equal 1-morphisms on the right agree. -/
theorem interchange_congr_right {i j l : ι} {a a' : C.hom i j} {b b' : C.hom j l} (f : a ⟶ a')
    {g g' : b ⟶ b'} (h : g = g') : (C.interchange f g).hom =
      eqToHom (by rw [h]) ≫ (C.interchange f g').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The interchange with an identity on the left is an identity. -/
theorem interchange_id_left {i j l : ι} (a : C.hom i j) {b b' : C.hom j l} (g : b ⟶ b') :
    (C.interchange (𝟙 a) g).hom = eqToHom (by
      rw [(C.right b).map_id, (C.right b').map_id, Strict.id_comp, Strict.comp_id]) := by
  refine eq_eqToHom_of_pasting_left ((C.right b).map_id a) ((C.right b').map_id a)
    (C.interchange (𝟙 a) g) (by rw [(C.right b).map_id, Strict.id_comp])
    (by rw [(C.right b').map_id, Strict.id_comp]) ?_
  have h := C.interchange_comp_left (𝟙 a) (𝟙 a) g
  rw [C.interchange_congr_left (Strict.id_comp (𝟙 a)) g] at h
  have h' := congrArg (fun t => eqToHom (by rw [(C.right b).map_comp]) ≫ t ≫
    eqToHom (by rw [(C.right b').map_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- The interchange with an identity on the right is an identity. -/
theorem interchange_id_right {i j l : ι} {a a' : C.hom i j} (f : a ⟶ a') (b : C.hom j l) :
    (C.interchange f (𝟙 b)).hom = eqToHom (by
      rw [(C.left a').map_id, (C.left a).map_id, Strict.id_comp, Strict.comp_id]) := by
  refine eq_eqToHom_of_pasting_right ((C.left a).map_id b) ((C.left a').map_id b)
    (C.interchange f (𝟙 b)) (by rw [(C.left a').map_id, Strict.id_comp])
    (by simp only [(C.left a).map_id, Strict.id_comp]) ?_
  have h := C.interchange_comp_right f (𝟙 b) (𝟙 b)
  rw [C.interchange_congr_right f (Strict.id_comp (𝟙 b))] at h
  have h' := congrArg (fun t => eqToHom (by rw [(C.left a').map_comp]) ≫ t ≫
    eqToHom (by rw [(C.left a).map_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- The whiskerings and interchanges of a linear Gray category. -/
def grayData : DefectTQFT.GrayData.{u, u, u, 0} where
  Obj := ι
  Hom i j := C.hom i j
  id := C.unit
  obj := C.tensor
  rmap X g := ((C.right g).map _ _).obj X
  lmap f _ _ Y := ((C.left f).map _ _).obj Y
  rmap₂ η g := ((C.right g).map _ _).map η
  lmap₂ f _ _ _ _ θ := ((C.left f).map _ _).map θ
  rmap_id f g := (C.right g).map_id f
  lmap_id f g := (C.left f).map_id g
  rmap_comp X X' g := (C.right g).map_comp X X'
  lmap_comp f _ _ _ Y Y' := (C.left f).map_comp Y Y'
  rmap₂_id _ _ := CategoryTheory.Functor.map_id _ _
  lmap₂_id _ _ _ _ := CategoryTheory.Functor.map_id _ _
  rmap₂_comp _ _ _ := Functor.map_comp _ _ _
  lmap₂_comp _ _ _ _ _ _ _ _ := Functor.map_comp _ _ _
  rmap₂_whiskerLeft X _ _ η g := (C.right g).map_whiskerLeft X η
  rmap₂_whiskerRight η Z g := (C.right g).map_whiskerRight η Z
  lmap₂_whiskerLeft f _ _ _ Y _ _ θ := (C.left f).map_whiskerLeft Y θ
  lmap₂_whiskerRight f _ _ _ _ _ θ Z := (C.left f).map_whiskerRight θ Z
  tens := C.interchange
  tens_natural_left := C.interchange_natural_left
  tens_natural_right := C.interchange_natural_right
  tens_id_left := C.interchange_id_left
  tens_id_right := C.interchange_id_right
  tens_comp_left X X' Y := (C.interchange_comp_left X X' Y).trans (by
    simp [Strict.associator_eqToIso])
  tens_comp_right X Y Y' := (C.interchange_comp_right X Y Y').trans (by
    simp [Strict.associator_eqToIso])
  obj_assoc := C.tensor_assoc
  rmap_rmap X g h := obj_heq_of_heq (C.tensor_assoc _ g h) (C.tensor_assoc _ g h)
    (C.right_tensor g h _ _) X
  rmap_lmap f _ _ Y h := (obj_heq_of_heq (C.tensor_assoc f _ h).symm (C.tensor_assoc f _ h).symm
    (C.left_right f h _ _) Y).symm
  lmap_lmap f g _ _ Z := (obj_heq_of_heq (C.tensor_assoc f g _).symm (C.tensor_assoc f g _).symm
    (C.left_tensor f g _ _) Z).symm
  rmap₂_rmap₂ η g h := map_heq_of_heq (C.tensor_assoc _ g h) (C.tensor_assoc _ g h)
    (C.right_tensor g h _ _) η
  rmap₂_lmap₂ f _ _ _ _ θ h := (map_heq_of_heq (C.tensor_assoc f _ h).symm
    (C.tensor_assoc f _ h).symm (C.left_right f h _ _) θ).symm
  lmap₂_lmap₂ f g _ _ _ _ θ := (map_heq_of_heq (C.tensor_assoc f g _).symm
    (C.tensor_assoc f g _).symm (C.left_tensor f g _ _) θ).symm
  tens_rmap_left X g _ _ Z := C.middle_interchange g X Z
  tens_lmap_left f _ _ Y _ _ Z := (C.left_interchange f Y Z).symm
  tens_rmap_right X _ _ Y h := C.right_interchange h X Y
  id_obj := C.unit_tensor
  obj_id := C.tensor_unit
  lmap_id_obj X := obj_heq_of_heq (C.unit_tensor _) (C.unit_tensor _) (C.left_unit _ _) X
  rmap_obj_id X := obj_heq_of_heq (C.tensor_unit _) (C.tensor_unit _) (C.right_unit _ _) X
  lmap₂_id_obj η := map_heq_of_heq (C.unit_tensor _) (C.unit_tensor _) (C.left_unit _ _) η
  rmap₂_obj_id η := map_heq_of_heq (C.tensor_unit _) (C.tensor_unit _) (C.right_unit _ _) η

end HigherFusion.LinearGrayCat
