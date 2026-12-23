import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Conjugation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Inner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords

/-!
# Inner automorphisms of linear Gray categories with a central functor

The inner automorphism of strictly invertible objects `g i` respects a central functor: the
half-braidings with the objects `g i` are the isomorphisms that belong to it.

## Main definitions

* `FurtherProofs.RelativeProduct.inner`: the inner automorphism as a morphism of linear Gray
  categories with a central functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

theorem Conjugates.eq_inner {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}
    {g : Gauge D} {σ : D ⟶ D} (h : Conjugates D g.obj σ) : σ = g.inner :=
  functor_ext fun {i j x y _ _} α => by
    refine Eq.trans ?_ (cell_map_congr (D.right (g.inv j)) (h α)).symm
    rw [cell_right_tensor, g.obj_inv]
    exact (cell_functor (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) _).symm

end FurtherProofs.GrayCategories

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (Gauge Conjugates)
open MonoidalCategory (tensorObj tensorUnit)
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j l m : ι}
  (g : Gauge X.toGrayCat)

theorem endMap_inner (z : X.toGrayCat.EndUnit i) : (g.inner.endMap i).obj z =
    (castEnd (g.obj_inv i)).obj (((X.toGrayCat.right (g.inv i)).map _ _).obj
      ((X.toGrayCat.actLeft (g.obj i)).obj z)) := by
  refine eq_of_heq ((castEnd_obj_heq _ _).trans (HEq.trans ?_ (castEnd_obj_heq _ _).symm))
  exact map_obj_heq _ (X.toGrayCat.tensor_unit _) (X.toGrayCat.tensor_unit _)
    (castEnd_obj_heq _ _).symm

theorem castEnd_actRight (z : X.toGrayCat.EndUnit i) :
    (castEnd (g.obj_inv i)).obj (((X.toGrayCat.right (g.inv i)).map _ _).obj
      ((X.toGrayCat.actRight (g.obj i)).obj z)) = z := by
  rw [← X.toGrayCat.actRight_tensor]
  refine eq_of_heq ((castEnd_obj_heq _ _).trans ((castEnd_obj_heq _ _).trans ?_))
  rw [g.obj_inv]
  exact heq_obj (X.toGrayCat.tensor_unit _) (X.toGrayCat.tensor_unit _)
    (X.toGrayCat.right_unit _ _) z

/-- The half-braidings with `g i`, as isomorphisms between the values of the central functor and
their images. -/
def innerIso (i : ι) (e : E) : (g.inner.endMap i).obj (endo X e i) ≅ endo X e i :=
  eqToIso (endMap_inner X g _) ≪≫ (castEnd (g.obj_inv i)).mapIso
    (((X.toGrayCat.right (g.inv i)).map _ _).mapIso (X.central.halfBraiding e (g.obj i)).symm) ≪≫
      eqToIso (castEnd_actRight X g _)

theorem cell_innerIso (i : ι) (e : E) : cell (innerIso X g i e).hom =
    tensorRight X.toGrayCat (g.inv i) (halfInv X e (g.obj i)) := by
  rw [innerIso, Iso.trans_hom, Iso.trans_hom]
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom (endMap_inner X g _))
    (cell_comp _ _)).trans ((one_mul _).trans ((congrArg (_ * ·)
      (cell_eqToHom (castEnd_actRight X g _))).trans ((mul_one _).trans ?_))))
  exact cell_castEnd _ _

theorem mapFun_inner (s : Cells (X.toGrayCat.hom i j)) : mapFun (g.inner.fn i j) s =
    tensorRight X.toGrayCat (g.inv j) (tensorLeft X.toGrayCat (g.obj i) s) := by
  refine DFunLike.congr_fun (hom_ext (φ := mapFun (g.inner.fn i j))
    (ψ := (tensorRight X.toGrayCat (g.inv j)).comp (tensorLeft X.toGrayCat (g.obj i)))
    fun η => rfl) s

theorem left_act_of_eq {x : X.toGrayCat.hom i i} (h : x = X.toGrayCat.unit i) (e : E) :
    left (act X x e) = left (endo X e i) := by
  subst h
  have h := X.toGrayCat.tensor_unit (X.toGrayCat.unit i)
  exact (left_act X _ e).trans (left_heq h h (heq_obj h h (X.toGrayCat.right_unit _ _) _))

theorem right_endMap_inner (z : X.toGrayCat.EndUnit i) :
    right ((g.inner.endMap i).obj z) = right (((X.toGrayCat.left (g.obj i)).map _ _).obj
      ((X.toGrayCat.actRight (g.inv i)).obj z)) := by
  rw [endMap_inner, right_castEnd, X.toGrayCat.act_middle]

/-- The half-braiding with a unit. -/
theorem half_unitObj (e : E) (i : ι) : half X e (X.toGrayCat.unit i) = 1 := by
  have h := half_mul_halfInv X e (X.toGrayCat.unit i)
  rwa [halfInv_unitObj, mul_one] at h

/-- The half-braiding with an inverse. -/
theorem tensorLeft_halfInv (e : E) (i : ι) : tensorLeft X.toGrayCat (g.inv i)
    (tensorRight X.toGrayCat (g.inv i) (halfInv X e (g.obj i))) = half X e (g.inv i) := by
  have h := half_tensorObj X e (g.inv i) (g.obj i)
  have h₂ := congrArg (fun s => tensorRight X.toGrayCat (g.inv i)
    (s * tensorLeft X.toGrayCat (g.inv i) (halfInv X e (g.obj i)))) h
  rw [g.inv_obj, half_unitObj, one_mul, mul_assoc, ← map_mul, half_mul_halfInv, map_one, mul_one,
    ← tensorRight_tensor, g.obj_inv, tensorRight_unit] at h₂
  rw [tensorLeft_tensorRight, h₂]

/-- The inner automorphism of strictly invertible objects, as a morphism of linear Gray categories
with a central functor. -/
def inner : X ⟶ X :=
  centralHom g.inner (innerIso X g)
    (fun i {e e'} s => by
      have h := passLeft_natural X s (g.obj i) (g.inv i)
      rw [cell_passLeft, cell_passLeft, actMap_eq, actMap_eq, g.obj_inv, tensorRight_unit,
        tensorLeft_tensorRight] at h
      rw [cell_innerIso, cell_innerIso, mapFun_inner]
      exact h)
    (fun i => by
      have h := passLeft_unit X (g.obj i) (g.inv i)
      rw [cell_passLeft, cell_actUnit, cell_actUnit, g.obj_inv, tensorRight_unit,
        tensorLeft_tensorRight] at h
      rw [cell_innerIso, mapFun_inner]
      exact h)
    (fun i e e' => by
      have h := passLeft_tensor X e e' (g.obj i) (g.inv i)
      rw [cell_passLeft, cell_passLeft, cell_passLeft, cell_actTensor, cell_actTensor,
        left_act_of_eq X (g.obj_inv i), tensorLeft_tensorRight] at h
      rw [cell_innerIso, cell_innerIso, cell_innerIso, mapFun_inner, right_endMap_inner]
      refine h.trans (congrArg₂ (· * ·) rfl ?_)
      rw [g.obj_inv, tensorRight_unit]
      rfl)
    (fun e {i j} x => by
      rw [cell_innerIso, cell_innerIso, mapFun_inner]
      have h₁ : tensorRight X.toGrayCat (g.inner.obj i j x)
          (tensorRight X.toGrayCat (g.inv i) (halfInv X e (g.obj i))) =
            tensorRight X.toGrayCat (g.inv j)
              (tensorRight X.toGrayCat x (halfInv X e (g.obj i))) := by
        rw [← tensorRight_tensor, ← tensorRight_tensor]
        refine congrArg (tensorRight X.toGrayCat · _) ?_
        exact (congrArg _ (X.toGrayCat.tensor_assoc _ _ _)).trans (g.inv_obj_tensor _)
      have h₂ : half X e (g.inner.obj i j x) = _ := half_tensorObj X e _ _
      change _ = _ * half X e (g.inner.obj i j x)
      rw [h₁, h₂, half_tensorObj, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, halfInv_mul_half,
        map_one, one_mul]
      refine congrArg₂ (· * ·) rfl ?_
      exact (tensorLeft_tensor _ _ _ _).trans (congrArg _ (tensorLeft_halfInv X g e j)))

theorem cell_compatIso_inner (i : ι) (e : E) : cell (compatIso (inner X g) i e).hom =
    tensorRight X.toGrayCat (g.inv i) (halfInv X e (g.obj i)) :=
  cell_innerIso X g i e

theorem inner_one : inner X (Gauge.one X.toGrayCat) = 𝟙 X :=
  centralHom_ext Gauge.inner_one fun i e => by
    rw [cell_compatIso_inner, cell_compatIso_id]
    exact (congrArg _ (halfInv_unitObj X e i)).trans (map_one _)

theorem inner_mul (h : Gauge X.toGrayCat) : inner X (g.mul h) = inner X h ≫ inner X g :=
  centralHom_ext (g.inner_mul h) fun i e => by
    rw [cell_compatIso_inner, cell_compatIso_comp, cell_compatIso_inner, cell_compatIso_inner]
    refine Eq.trans ?_ (congrArg (· * _) (mapFun_inner X g _)).symm
    refine (congrArg _ (halfInv_tensorObj X e (g.obj i) (h.obj i))).trans
      ((tensorRight_tensor _ _ _ _).trans ((congrArg _ (map_mul _ _ _)).trans
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_))))
    · rw [tensorLeft_tensorRight]
    · rw [← tensorRight_tensor _ (h.obj i), h.obj_inv, tensorRight_unit]

theorem tensorLeft_compatIso {Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y) (e : E)
    (x : X.toGrayCat.hom i j) :
    tensorLeft Y.toGrayCat (Ψ.functor.obj i j x) (cell (compatIso Ψ j e).hom) *
        halfInv Y e (Ψ.functor.obj i j x) =
      mapFun (Ψ.functor.fn i j) (halfInv X e x) *
        tensorRight Y.toGrayCat (Ψ.functor.obj i j x) (cell (compatIso Ψ i e).hom) := by
  have h := congrArg (mapFun (Ψ.functor.fn i j) (halfInv X e x) * · *
    halfInv Y e (Ψ.functor.obj i j x)) (compatIso_half Ψ e x)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (· * _) (Eq.trans ?_ (mul_assoc _ _ _))
    rw [← map_mul]
    exact ((congrArg (· * _) ((congrArg _ (halfInv_mul_half X e x)).trans (map_one _))).trans
      (one_mul _)).symm
  · refine (mul_assoc _ _ _).trans (congrArg (_ * ·) ((mul_assoc _ _ _).trans ?_))
    exact (congrArg (_ * ·) (half_mul_halfInv Y e _)).trans (mul_one _)

theorem inner_comp {Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y) :
    inner X g ≫ Ψ = Ψ ≫ inner Y (g.map Ψ.functor) :=
  centralHom_ext (g.inner_comp Ψ.functor) fun i e => by
    rw [cell_compatIso_comp, cell_compatIso_comp, cell_compatIso_inner, cell_compatIso_inner]
    refine Eq.trans ?_ (congrArg (· * _) (mapFun_inner Y (g.map Ψ.functor) _)).symm
    refine Eq.trans ?_ (map_mul _ _ _)
    refine Eq.trans ?_ (congrArg _ (tensorLeft_compatIso X Ψ e (g.obj i))).symm
    rw [map_mul, mapFun_tensorRight, ← tensorRight_tensor]
    refine congrArg₂ (· * ·) rfl ?_
    exact ((congrArg (fun x => tensorRight Y.toGrayCat x (cell (compatIso Ψ i e).hom))
      ((g.map Ψ.functor).obj_inv i)).trans (tensorRight_unit _ _)).symm

/-- Conjugation by objects of order two which pass the objects of `E` by an involution. -/
theorem comp_inner_eq_twist (θ : MonoidalInvolution E) (hg : g.mul g = Gauge.one X.toGrayCat)
    {σ : X ⟶ X} (hσ : Conjugates X.toGrayCat g.obj σ.functor)
    (hσ' : ∀ i e, cell (compatIso σ i e).hom = 1)
    (hθ : ∀ e i, half X e (g.obj i) = actMap X (g.obj i) (θ.natIso.hom.app e)) :
    σ ≫ inner X g = (CentralCat.twist θ).app X := by
  have h : σ.functor = g.inner := hσ.eq_inner
  refine centralHom_ext ?_ fun i e => ?_
  · change σ.functor ≫ g.inner = 𝟙 _
    rw [h, ← g.inner_mul, hg, Gauge.inner_one]
  · have h₀ : halfInv X e (g.obj i) = actMap X (g.obj i) (θ.natIso.hom.app e) :=
      left_inv_eq_right_inv (halfInv_mul_half X e (g.obj i)) (by
        rw [hθ, ← actMap_comp]
        exact (congrArg _ (θ.toIdInvolution.square e)).trans (actMap_id X _ e))
    rw [cell_compatIso_comp, hσ', map_one, one_mul, cell_compatIso_inner, h₀, actMap_eq,
      ← tensorRight_tensor, g.obj_inv, tensorRight_unit]
    exact (congrArg cell (CentralCat.Hom.twist_app θ X i e)).symm

end FurtherProofs.RelativeProduct
