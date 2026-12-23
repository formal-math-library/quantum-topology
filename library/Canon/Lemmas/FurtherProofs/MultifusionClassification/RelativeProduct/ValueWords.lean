/-
Functors over a braided functor in words of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords

/-!
# Functors over a braided functor

A morphism of linear Gray categories over a braided functor `t` takes the action of an object `e` to
the action of `t e`.  These isomorphisms are natural, respect tensor products and units, and are
compatible with the passages past 1-morphisms and objects.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

namespace Cells

/-- The components of an equality of functors have the element `1`. -/
theorem cell_eqToIso_app {B : Type*} [Bicategory B] {a b : B} {A : Type*} [Category A]
    {F G : A ⥤ (a ⟶ b)} (h : F = G) (x : A) : cell ((eqToIso h).hom.app x) = 1 := by
  subst h; exact cell_id _

end Cells

namespace RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct valueActIso restricted)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}
  (Φ : X ⟶ restricted t Y) {i j l : ι}

/-- The strict functor of a morphism over `t`. -/
abbrev under : LinearGrayCat.Functor X.toGrayCat Y.toGrayCat := Φ.functor

/-- The element of the isomorphism between the value of the action of an object and the action on
the value. -/
def value (x : X.toGrayCat.hom i j) (e : E) : Cells (Y.toGrayCat.hom i j) :=
  cell (valueActIso Φ x e).hom

/-- The element of the compatibility of the central functors. -/
def compat (i : ι) (e : E) : Cells (Y.toGrayCat.hom i i) := cell ((Φ.compat.iso i).hom.app e)

theorem value_eq (x : X.toGrayCat.hom i j) (e : E) :
    value Φ x e = tensorRight Y.toGrayCat ((under Φ).obj i j x) (compat Φ i e) := by
  refine (cell_comp _ _).trans ?_
  exact (congrArg₂ (· * ·) (cell_eqToIso_app _ e) (cell_castEnd _ _)).trans (one_mul _)

/-- The values on endomorphisms of a unit. -/
theorem mapFun_endo {z z' : X.toGrayCat.EndUnit i} (η : z ⟶ z') :
    mapFun ((under Φ).fn i i) (cell η) = cell (((under Φ).endMap i).map η) :=
  (cell_castEnd _ _).symm

theorem compat_natural {e e' : E} (s : e ⟶ e') :
    mapFun ((under Φ).fn i i) (cell ((X.central.fn i).map s)) * compat Φ i e' =
      compat Φ i e * cell ((Y.central.fn i).map (t.map s)) := by
  rw [mapFun_endo, compat, compat]
  refine (cell_comp _ _).symm.trans ((congrArg cell ((Φ.compat.iso i).hom.naturality s)).trans
    (cell_comp _ _))

theorem value_natural (x : X.toGrayCat.hom i j) {e e' : E} (s : e ⟶ e') :
    mapFun ((under Φ).fn i j) (actMap X x s) * value Φ x e' =
      value Φ x e * actMap Y ((under Φ).obj i j x) (t.map s) := by
  rw [actMap_eq, mapFun_tensorRight, value_eq, value_eq, actMap_eq]
  refine (map_mul _ _ _).symm.trans ((congrArg _ (compat_natural Φ s)).trans (map_mul _ _ _))

open scoped MonoidalCategory

theorem compat_tensor (i : ι) (e e' : E) : mapFun ((under Φ).fn i i)
      (cell (f := endo X e i ≫ endo X e' i) (Functor.LaxMonoidal.μ (X.central.fn i) e e')) *
        compat Φ i (e ⊗ e') =
      right (((under Φ).endMap i).obj (endo X e' i)) (compat Φ i e) *
        left (endo Y (t.obj e) i) (compat Φ i e') *
        cell (f := endo Y (t.obj e) i ≫ endo Y (t.obj e') i)
          (Functor.LaxMonoidal.μ (Y.central.fn i) (t.obj e) (t.obj e')) *
        cell ((Y.central.fn i).map (Functor.LaxMonoidal.μ t e e')) := by
  have h := congrArg cell ((Φ.compat.isMonoidal i).tensor e e')
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (cell_comp _ _).symm
    refine congrArg (· * _) ((mapFun_endo Φ _).trans ?_)
    refine Eq.trans ?_ (congrArg cell (Functor.LaxMonoidal.comp_μ (X.central.fn i)
      ((under Φ).endMap i) e e')).symm
    exact ((cell_comp _ _).trans ((congrArg (· * _) (cell_eqToHom
      ((under Φ).endMap_comp i _ _).symm)).trans (one_mul _))).symm
  · refine (cell_comp _ _).trans ((congrArg₂ (· * ·) ?_ ?_).trans (mul_assoc _ _ _).symm)
    · refine (congrArg cell (MonoidalCategory.tensorHom_def _ _)).trans ((cell_comp _ _).trans ?_)
      exact congrArg₂ (· * ·) (right_cell _ _).symm (left_cell _ _).symm
    · exact (congrArg cell (Functor.LaxMonoidal.comp_μ t (Y.central.fn i) e e')).trans
        (cell_comp _ _)

theorem compat_unit (i : ι) : mapFun ((under Φ).fn i i)
      (cell (f := 𝟙 (X.toGrayCat.unit i)) (Functor.LaxMonoidal.ε (X.central.fn i))) *
        compat Φ i (𝟙_ E) =
      cell (f := 𝟙 (Y.toGrayCat.unit i)) (Functor.LaxMonoidal.ε (Y.central.fn i)) *
        cell ((Y.central.fn i).map (Functor.LaxMonoidal.ε t)) := by
  have h := congrArg cell (Φ.compat.isMonoidal i).unit
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (cell_comp _ _).symm
    refine congrArg (· * _) ((mapFun_endo Φ _).trans ?_)
    refine Eq.trans ?_ (congrArg cell (Functor.LaxMonoidal.comp_ε (X.central.fn i)
      ((under Φ).endMap i))).symm
    exact ((cell_comp _ _).trans ((congrArg (· * _) (cell_eqToHom
      ((under Φ).endMap_id i).symm)).trans (one_mul _))).symm
  · exact (congrArg cell (Functor.LaxMonoidal.comp_ε t (Y.central.fn i))).trans (cell_comp _ _)

theorem value_tensor (x : X.toGrayCat.hom i j) (e e' : E) :
    mapFun ((under Φ).fn i j) (cell (actTensor X x e e').hom) * value Φ x (e ⊗ e') =
      right ((((under Φ).fn i j).map x x).obj (act X x e')) (value Φ x e) *
        left (act Y ((under Φ).obj i j x) (t.obj e)) (value Φ x e') *
        cell (actTensor Y ((under Φ).obj i j x) (t.obj e) (t.obj e')).hom *
        actMap Y ((under Φ).obj i j x) (Functor.LaxMonoidal.μ t e e') := by
  have h := congrArg (tensorRight Y.toGrayCat ((under Φ).obj i j x)) (compat_tensor Φ i e e')
  rw [map_mul, map_mul, map_mul, map_mul] at h
  have h₁ : right ((((under Φ).fn i j).map x x).obj (act X x e')) = right
      (((Y.toGrayCat.right ((under Φ).obj i j x)).map _ _).obj
        (((under Φ).endMap i).obj (endo X e' i))) :=
    (congrArg right (CategoryTheory.Functor.congr_obj ((under Φ).actRight_comp_fn x) _)).trans
      (right_castEnd _ _)
  have h₂ : tensorRight Y.toGrayCat ((under Φ).obj i j x)
      (right (((under Φ).endMap i).obj (endo X e' i)) (compat Φ i e)) = _ := mapFun_right _ _ _
  have h₃ : tensorRight Y.toGrayCat ((under Φ).obj i j x)
      (left (endo Y (t.obj e) i) (compat Φ i e')) = _ := mapFun_left _ _ _
  rw [h₂, h₃] at h
  rw [cell_actTensor, mapFun_tensorRight, value_eq, value_eq, value_eq, cell_actTensor, actMap_eq,
    left_act, h₁]
  exact h

theorem value_unit (x : X.toGrayCat.hom i j) :
    mapFun ((under Φ).fn i j) (cell (actUnit X x).hom) * value Φ x (𝟙_ E) =
      cell (actUnit Y ((under Φ).obj i j x)).hom *
        actMap Y ((under Φ).obj i j x) (Functor.LaxMonoidal.ε t) := by
  have h := congrArg (tensorRight Y.toGrayCat ((under Φ).obj i j x)) (compat_unit Φ i)
  rw [cell_actUnit, mapFun_tensorRight, value_eq, cell_actUnit, actMap_eq]
  exact (map_mul _ _ _).symm.trans (h.trans (map_mul _ _ _))

/-- The passage past a 1-morphism is preserved. -/
theorem value_pass {x y : X.toGrayCat.hom i j} (e : E) (p : x ⟶ y) :
    mapFun ((under Φ).fn i j) (cell (pass X e p).hom) *
        left ((((under Φ).fn i j).map x y).obj p) (value Φ y e) =
      right ((((under Φ).fn i j).map x y).obj p) (value Φ x e) *
        cell (pass Y (t.obj e) ((((under Φ).fn i j).map x y).obj p)).hom := by
  have h := cross_natural_left Y.toGrayCat ((Φ.compat.iso i).hom.app e)
    ((((under Φ).fn i j).map x y).obj p)
  rw [unit_obj, unit_obj'] at h
  rw [cell_pass, cell_pass, mapFun_cross, value_eq, value_eq]
  exact (congrArg (· * _) (cross_castEnd_left ((under Φ).obj_unit i) _ _).symm).trans h.symm

/-- The half-braidings are preserved. -/
theorem value_half (e : E) (a : X.toGrayCat.hom i j) :
    mapFun ((under Φ).fn i j) (half X e a) *
        tensorLeft Y.toGrayCat ((under Φ).obj i j a) (compat Φ j e) =
      tensorRight Y.toGrayCat ((under Φ).obj i j a) (compat Φ i e) *
        half Y (t.obj e) ((under Φ).obj i j a) := by
  have h := congrArg cell (Φ.compat.halfBraiding e a)
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (cell_comp _ _).symm
    refine congrArg (_ * ·) (Eq.trans ?_ (cell_comp _ _).symm)
    exact ((congrArg₂ (· * ·) (cell_eqToHom (CategoryTheory.Functor.congr_obj
      ((under Φ).actLeft_comp_fn a) _)) (actLeft_eq ((under Φ).obj i j a) _)).trans
        (one_mul _)).symm
  · refine (cell_comp _ _).trans ?_
    refine (congrArg₂ (· * ·) (cell_eqToHom (CategoryTheory.Functor.congr_obj
      ((under Φ).actRight_comp_fn a) _)) (cell_comp _ _)).trans ((one_mul _).trans ?_)
    exact congrArg (· * _) (actRight_eq ((under Φ).obj i j a) _)

theorem value_halfInv (e : E) (a : X.toGrayCat.hom i j) :
    mapFun ((under Φ).fn i j) (halfInv X e a) *
        tensorRight Y.toGrayCat ((under Φ).obj i j a) (compat Φ i e) =
      tensorLeft Y.toGrayCat ((under Φ).obj i j a) (compat Φ j e) *
        halfInv Y (t.obj e) ((under Φ).obj i j a) := by
  have h₁ := congrArg (mapFun ((under Φ).fn i j)) (halfInv_mul_half X e a)
  have h₂ := half_mul_halfInv Y (t.obj e) ((under Φ).obj i j a)
  rw [map_mul, map_one] at h₁
  calc _ = mapFun ((under Φ).fn i j) (halfInv X e a) *
        (tensorRight Y.toGrayCat ((under Φ).obj i j a) (compat Φ i e) *
          half Y (t.obj e) ((under Φ).obj i j a)) * halfInv Y (t.obj e) ((under Φ).obj i j a) := by
        rw [mul_assoc, mul_assoc, h₂, mul_one]
    _ = _ := by
        rw [← value_half, ← mul_assoc, h₁, one_mul]

/-- The passage past an object is preserved. -/
theorem value_passLeft (e : E) (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l) :
    mapFun ((under Φ).fn i l) (cell (passLeft X e a x).hom) *
        value Φ (X.toGrayCat.tensor a x) e =
      tensorLeft Y.toGrayCat ((under Φ).obj i j a) (value Φ x e) *
        cell (passLeft Y (t.obj e) ((under Φ).obj i j a) ((under Φ).obj j l x)).hom := by
  have h := congrArg (tensorRight Y.toGrayCat ((under Φ).obj j l x)) (value_halfInv Φ e a)
  rw [map_mul, map_mul, ← tensorRight_tensor, ← tensorLeft_tensorRight, ← mapFun_tensorRight] at h
  rw [cell_passLeft, cell_passLeft, value_eq, value_eq, (under Φ).obj_tensor]
  exact h

end RelativeProduct

end FurtherProofs
