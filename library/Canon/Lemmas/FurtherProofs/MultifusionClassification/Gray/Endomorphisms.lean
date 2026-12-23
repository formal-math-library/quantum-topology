/-
Strict functors of linear Gray categories that are equivalences on one object.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Pairing

/-!
# Equivalences on one object

In a linear Gray category with duals the 1-morphisms `y ⊗ y' ⟶ t` are the 1-morphisms between two
endomorphisms of the object in the middle.  So a strict functor that is an equivalence on the
endomorphisms of this object is one on all these 1-morphisms.

## Main definitions

* `GrayCategories.reverse D`: the linear Gray category with the products in the other order.

## Main results

* `isEquivalence_map_iff_unit`, `isEquivalence_map_iff_unit'`: 1-morphisms to an object with a dual
  and to a unit.
* `isEquivalence_map_of_endomorphisms`: equivalences on the endomorphisms of one object.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

variable {k : Type w} [Field k] {ι ι' : Type}

namespace GrayCategories

/-- A linear Gray category with the products in the other order. -/
def reverse (D : LinearGrayCat.{w, u} k ι) : LinearGrayCat.{w, u} k ι where
  hom i j := D.hom j i
  unit := D.unit
  tensor a b := D.tensor b a
  tensor_assoc a b c := (D.tensor_assoc c b a).symm
  unit_tensor := D.tensor_unit
  tensor_unit := D.unit_tensor
  left a := D.right a
  right b := D.left b
  left_unit := D.right_unit
  right_unit := D.left_unit
  left_tensor a b := D.right_tensor b a
  right_tensor a b := D.left_tensor b a
  left_right a b x y := (D.left_right b a x y).symm
  interchange f g := (D.interchange g f).symm
  interchange_natural_left η g := by
    have h := D.interchange_natural_right g η
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  interchange_natural_right f _ _ θ := by
    have h := D.interchange_natural_left θ f
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  interchange_comp_left f f' g := by
    refine (cancel_epi (D.interchange g (f ≫ f')).hom).1 ((Iso.hom_inv_id _).trans ?_)
    rw [D.interchange_comp_right g f f']
    simp
  interchange_comp_right f g g' := by
    refine (cancel_epi (D.interchange (g ≫ g') f).hom).1 ((Iso.hom_inv_id _).trans ?_)
    rw [D.interchange_comp_left g g' f]
    simp
  left_interchange c _ _ _ _ f g :=
    (cell_eq_iff.1 (cell_inv (e := ((D.right c).map _ _).mapIso (D.interchange g f))
      (cell_right_interchange D c g f))).2.2.2.2
  right_interchange c _ _ _ _ f g :=
    (cell_eq_iff.1 (cell_inv (e := ((D.left c).map _ _).mapIso (D.interchange g f))
      (cell_left_interchange D c g f))).2.2.2.2
  middle_interchange c _ _ _ _ f g :=
    (cell_eq_iff.1 (cell_inv (cell_middle_interchange D c g f).symm)).2.2.2.2

/-- A strict functor between the linear Gray categories with the products in the other order. -/
def reverseMap {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'} {F : ι → ι'}
    (Φ : LinearGrayCat.Functor D E F) : LinearGrayCat.Functor (reverse D) (reverse E) F where
  obj i j := Φ.obj j i
  fn i j := Φ.fn j i
  obj_unit := Φ.obj_unit
  obj_tensor a b := Φ.obj_tensor b a
  fn_left := Φ.fn_right
  fn_right := Φ.fn_left
  fn_interchange p q :=
    (cell_eq_iff.1 (cell_inv (e := ((Φ.fn _ _).map _ _).mapIso (D.interchange q p))
      (cell_fn_interchange Φ q p))).2.2.2.2

end GrayCategories

namespace CoherentSections

open GrayCategories

variable {F : ι → ι'} {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'}
  (Φ : LinearGrayCat.Functor D E F) {i j : ι} {x : D.hom i j} {y : D.hom j i}

/-- Strict functors respect pairings. -/
theorem toPairing_comp_map (ev : D.tensor y x ⟶ D.unit j) (w : D.hom j i) :
    toPairing ev w ⋙ (Φ.fn j j).map _ _ ⋙ precomp _ (eqToHom (Φ.obj_tensor w x).symm) ⋙
      postcomp _ (eqToHom (Φ.obj_unit j)) =
        (Φ.fn j i).map w y ⋙ toPairing (ArrowClasses.mapEv Φ ev) (Φ.obj j i w) := by
  refine eq_of_heq (heq_functor rfl rfl fun {a b} α => ?_)
  have h (x x' y y' : E.hom (F j) (F j)) (h : x' = x) (h' : y = y') {f g : x ⟶ y} (θ : f ⟶ g) :
      cell ((eqToHom h ◁ θ) ▷ eqToHom h') = cell θ := by
    subst h h'
    rw [eqToHom_refl, eqToHom_refl, cell_whiskerRight, cell_whiskerLeft, horiz_assoc, horiz_arr_id,
      arr_id_horiz]
  refine (h _ _ _ _ _ _ _).trans ?_
  change cell (((Φ.fn j j).map _ _).map (((D.right x).map w y).map α ▷ ev)) =
    cell ((((E.right _).map _ _).map (((Φ.fn j i).map w y).map α)) ▷ _)
  rw [cell_whiskerRight, ArrowClasses.mapEv, arr_eqToHom_comp, arr_comp_eqToHom, ← cell_fn_right]
  have h₂ := cell_map_horiz (Φ.fn j j) (((D.right x).map w y).map α) (𝟙 ev)
  rw [whiskerLeft_id, Category.comp_id, CategoryTheory.Functor.map_id] at h₂
  exact h₂

/-- A strict functor is an equivalence on the 1-morphisms to `y` if it is one on the corresponding
1-morphisms to the unit, and conversely. -/
theorem isEquivalence_map_iff_unit (h : D.IsDualPair x y) (w : D.hom j i) :
    ((Φ.fn j i).map w y).IsEquivalence ↔
      ((Φ.fn j j).map (D.tensor w x) (D.unit j)).IsEquivalence := by
  obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
  have h₁ := isEquivalence_toPairing w h
  have h₂ := isEquivalence_toPairing (Φ.obj j i w) (h.map Φ)
  have e := toPairing_comp_map Φ ev w
  have he {a b : E.hom (F j) (F j)} (h : a = b) : Bicategory.IsEquivalence (eqToHom h) := by
    subst h
    exact Bicategory.isEquivalence_id a
  have h₃ := isEquivalence_precomp (he (Φ.obj_tensor w x).symm) (Φ.obj j j (D.unit j))
  have h₄ := isEquivalence_postcomp (he (Φ.obj_unit j)) (E.tensor (Φ.obj j i w) (Φ.obj i j x))
  constructor
  · intro h₅
    have h₆ : (toPairing ev w ⋙ (Φ.fn j j).map _ _ ⋙
        precomp _ (eqToHom (Φ.obj_tensor w x).symm) ⋙
          postcomp _ (eqToHom (Φ.obj_unit j))).IsEquivalence := by
      rw [e]
      infer_instance
    have h₇ : ((Φ.fn j j).map _ _ ⋙ precomp _ (eqToHom (Φ.obj_tensor w x).symm) ⋙
        postcomp _ (eqToHom (Φ.obj_unit j))).IsEquivalence :=
      Functor.isEquivalence_of_comp_left (toPairing ev w) _
    exact Functor.isEquivalence_of_comp_right _ (precomp _ (eqToHom (Φ.obj_tensor w x).symm) ⋙
          postcomp _ (eqToHom (Φ.obj_unit j)))
  · intro h₅
    have h₆ : ((Φ.fn j i).map w y ⋙
        toPairing (ArrowClasses.mapEv Φ ev) (Φ.obj j i w)).IsEquivalence := by
      rw [← e]
      infer_instance
    exact Functor.isEquivalence_of_comp_right _ (toPairing (ArrowClasses.mapEv Φ ev) (Φ.obj j i w))

/-- The same with the dual on the other side. -/
theorem isEquivalence_map_iff_unit' (h : D.IsDualPair x y) (w : D.hom i j) :
    ((Φ.fn i j).map w x).IsEquivalence ↔
      ((Φ.fn j j).map (D.tensor y w) (D.unit j)).IsEquivalence := by
  refine isEquivalence_map_iff_unit (reverseMap Φ) (x := y) (y := x) ?_ w
  obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
  exact ArrowClasses.isDualPair_iff.2 ⟨ev, coev, h.2, h.1⟩

/-- A strict functor that is an equivalence on the endomorphisms of an object is one on all
1-morphisms from products through this object. -/
theorem isEquivalence_map_of_endomorphisms (hD : D.HasDuals) {o : ι}
    (h : ∀ r s : D.hom o o, ((Φ.fn o o).map r s).IsEquivalence) (y : D.hom i o) (y' : D.hom o j)
    (t : D.hom i j) : ((Φ.fn i j).map (D.tensor y y') t).IsEquivalence := by
  obtain ⟨x, hx⟩ := (hD t).2
  obtain ⟨z, hz⟩ := (hD y).2
  obtain ⟨x', hx'⟩ := (hD z).2
  rw [isEquivalence_map_iff_unit Φ hx, D.tensor_assoc, ← isEquivalence_map_iff_unit' Φ hz,
    isEquivalence_map_iff_unit Φ hx']
  exact h _ _

end CoherentSections

end FurtherProofs
