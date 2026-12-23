/-
The passage of a braided category past the objects of a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.MonoidalUnits

/-!
# The passage past objects

The action of an object of `E` on a tensor product `a ⊗ x` is, up to the half-braiding with `a`, the
tensor product of `a` with its action on `x`.

* `half`, `halfInv`: the elements of the half-braidings.
* `passLeft`: the passage of an object of `E` past an object on the left.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j l m : ι}

/-- The passage of an object of `E` past an object. -/
def passLeft (e : E) (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l) :
    ((X.toGrayCat.left a).map x x).obj (act X x e) ≅ act X (X.toGrayCat.tensor a x) e :=
  eqToIso (X.toGrayCat.act_middle a x _).symm ≪≫
    ((X.toGrayCat.right x).map a a).mapIso (X.central.halfBraiding e a).symm ≪≫
    eqToIso (X.toGrayCat.actRight_tensor a x _).symm

theorem cell_passLeft (e : E) (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l) :
    cell (passLeft X e a x).hom =
      tensorRight X.toGrayCat x (cell (X.central.halfBraiding e a).inv) := by
  rw [passLeft, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp]
  exact (congrArg₂ (· * ·) (cell_eqToHom (X.toGrayCat.act_middle a x _).symm)
    (congrArg₂ (· * ·) rfl (cell_eqToHom (X.toGrayCat.actRight_tensor a x _).symm))).trans
      ((one_mul _).trans (mul_one _))

theorem actLeft_eq {D : LinearGrayCat.{w, u} k ι} (a : D.hom i j) {z z' : D.EndUnit j}
    (η : z ⟶ z') : cell ((D.actLeft a).map η) = tensorLeft D a (cell η) := cell_castEnd _ _

theorem actRight_eq {D : LinearGrayCat.{w, u} k ι} (a : D.hom i j) {z z' : D.EndUnit i}
    (η : z ⟶ z') : cell ((D.actRight a).map η) = tensorRight D a (cell η) := cell_castEnd _ _

theorem passLeft_natural {e e' : E} (s : e ⟶ e') (a : X.toGrayCat.hom i j)
    (x : X.toGrayCat.hom j l) :
    tensorLeft X.toGrayCat a (actMap X x s) * cell (passLeft X e' a x).hom =
      cell (passLeft X e a x).hom * actMap X (X.toGrayCat.tensor a x) s := by
  have h : tensorLeft X.toGrayCat a (cell ((X.central.fn j).map s)) *
      cell (X.central.halfBraiding e' a).inv = cell (X.central.halfBraiding e a).inv *
        tensorRight X.toGrayCat a (cell ((X.central.fn i).map s)) := by
    rw [← actLeft_eq, ← actRight_eq, ← cell_comp, ← cell_comp]
    refine congrArg cell ((Iso.eq_inv_comp _).2 ?_)
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact (X.central.natural_hom s a).symm
  rw [cell_passLeft, cell_passLeft, actMap_eq, actMap_eq, tensorLeft_tensorRight, ← map_mul, h,
    map_mul, tensorRight_tensor]

/-- The element of the half-braiding of an object. -/
def half (e : E) (a : X.toGrayCat.hom i j) : Cells (X.toGrayCat.hom i j) :=
  cell (X.central.halfBraiding e a).hom

/-- The element of the inverse of the half-braiding of an object. -/
def halfInv (e : E) (a : X.toGrayCat.hom i j) : Cells (X.toGrayCat.hom i j) :=
  cell (X.central.halfBraiding e a).inv

theorem half_mul_halfInv (e : E) (a : X.toGrayCat.hom i j) : half X e a * halfInv X e a = 1 := by
  rw [half, halfInv, ← cell_comp, Iso.hom_inv_id, cell_id]

theorem halfInv_mul_half (e : E) (a : X.toGrayCat.hom i j) : halfInv X e a * half X e a = 1 := by
  rw [half, halfInv, ← cell_comp, Iso.inv_hom_id, cell_id]

/-- The endomorphism of the unit of an object by which an object of `E` acts. -/
abbrev endo (e : E) (i : ι) : X.toGrayCat.EndUnit i := (X.central.fn i).obj e

/-- The element of the product of two actions on a unit. -/
def endTensor (e e' : E) (i : ι) : Cells (X.toGrayCat.hom i i) :=
  cell (f := endo X e i ≫ endo X e' i) (Functor.LaxMonoidal.μ (X.central.fn i) e e')

/-- The element of the action of the unit on a unit. -/
def endOne (i : ι) : Cells (X.toGrayCat.hom i i) :=
  cell (f := 𝟙 (X.toGrayCat.unit i)) (Functor.LaxMonoidal.ε (X.central.fn i))

theorem half_tensor' (e e' : E) (a : X.toGrayCat.hom i j) :
    tensorRight X.toGrayCat a (endTensor X e e' i) * half X (e ⊗ e') a =
      right ((X.toGrayCat.actRight a).obj (endo X e' i)) (half X e a) *
        left ((X.toGrayCat.actLeft a).obj (endo X e j)) (half X e' a) *
        tensorLeft X.toGrayCat a (endTensor X e e' j) := by
  have h := congrArg cell (X.central.monoidal e e' a)
  rw [cell_comp, cell_comp, cell_comp, cell_comp, cell_comp] at h
  rw [half, half, half, right_cell, left_cell, endTensor, endTensor]
  refine ((congrArg (· * _) (actRight_eq a _)).symm.trans h).trans ?_
  refine (congrArg₂ (· * ·) (cell_eqToHom (X.toGrayCat.actRight_comp a _ _)) (congrArg (_ * ·)
    (congrArg (_ * ·) (congrArg₂ (· * ·) (cell_eqToHom (X.toGrayCat.actLeft_comp a _ _).symm)
      (actLeft_eq a _))))).trans ?_
  rw [one_mul, one_mul, mul_assoc]

theorem cell_mu_left (e e' : E) (a : X.toGrayCat.hom i j) :
    cell (f := (X.toGrayCat.actLeft a).obj (endo X e j) ≫ (X.toGrayCat.actLeft a).obj (endo X e' j))
      (Functor.LaxMonoidal.μ (X.central.fn j ⋙ X.toGrayCat.actLeft a) e e') =
        tensorLeft X.toGrayCat a (endTensor X e e' j) := by
  refine (congrArg cell (Functor.LaxMonoidal.comp_μ (X.central.fn j) (X.toGrayCat.actLeft a)
    e e')).trans ?_
  rw [cell_comp]
  exact (congrArg₂ (· * ·) (cell_eqToHom (X.toGrayCat.actLeft_comp a _ _).symm)
    (cell_castEnd _ _)).trans (one_mul _)

theorem cell_unit_left (a : X.toGrayCat.hom i j) :
    cell (f := 𝟙 a) (Functor.LaxMonoidal.ε (X.central.fn j ⋙ X.toGrayCat.actLeft a)) =
      tensorLeft X.toGrayCat a (endOne X j) := by
  refine (congrArg cell (Functor.LaxMonoidal.comp_ε (X.central.fn j)
    (X.toGrayCat.actLeft a))).trans ?_
  rw [cell_comp]
  exact (congrArg₂ (· * ·) (cell_eqToHom ((congrArg (castEnd _).obj
    ((X.toGrayCat.left a).map_id _)).trans (castEnd_id _)).symm) (cell_castEnd _ _)).trans
      (one_mul _)

theorem half_unit (a : X.toGrayCat.hom i j) :
    tensorRight X.toGrayCat a (endOne X i) * half X (𝟙_ E) a =
      tensorLeft X.toGrayCat a (endOne X j) := by
  have h := congrArg (cell (f := 𝟙 a)) (unit_of_tensor
    (F := X.central.fn i ⋙ X.toGrayCat.actRight a) (G := X.central.fn j ⋙ X.toGrayCat.actLeft a)
    (NatIso.ofComponents (fun e => X.central.halfBraiding e a)
      (fun s => X.central.natural_hom s a)) ?_)
  · refine Eq.trans ?_ (h.trans (cell_unit_left X a))
    refine Eq.trans ?_ (cell_comp _ _).symm
    exact congrArg (· * _) (cell_actUnit X a).symm
  · refine cell_injective ((cell_comp _ _).trans (Eq.trans ?_ (cell_comp _ _).symm))
    refine (congrArg (· * _) (cell_actTensor X a _ _)).trans ((half_tensor' X _ _ a).trans
      (congrArg₂ (· * ·) ?_ (cell_mu_left X _ _ a).symm))
    rw [half, right_cell, left_cell, ← cell_comp]
    exact congrArg cell (MonoidalCategory.tensorHom_def _ _).symm

theorem tensorRight_endTensor (e e' : E) (x : X.toGrayCat.hom i j) :
    tensorRight X.toGrayCat x (endTensor X e e' i) = cell (actTensor X x e e').hom :=
  (cell_actTensor X x e e').symm

theorem tensorRight_endOne (x : X.toGrayCat.hom i j) :
    tensorRight X.toGrayCat x (endOne X i) = cell (actUnit X x).hom := (cell_actUnit X x).symm

theorem passLeft_unit (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l) :
    tensorLeft X.toGrayCat a (cell (actUnit X x).hom) * cell (passLeft X (𝟙_ E) a x).hom =
      cell (actUnit X (X.toGrayCat.tensor a x)).hom := by
  rw [cell_passLeft, ← tensorRight_endOne, tensorLeft_tensorRight, ← map_mul, ← half_unit,
    mul_assoc]
  refine (congrArg (fun t => tensorRight X.toGrayCat x (_ * t)) (half_mul_halfInv X _ a)).trans ?_
  rw [mul_one, tensorRight_endOne, tensorRight_actUnit]

theorem halfInv_tensor (e e' : E) (a : X.toGrayCat.hom i j) :
    tensorLeft X.toGrayCat a (endTensor X e e' j) * halfInv X (e ⊗ e') a =
      right ((X.toGrayCat.actLeft a).obj (endo X e' j)) (halfInv X e a) *
        left ((X.toGrayCat.actRight a).obj (endo X e i)) (halfInv X e' a) *
        tensorRight X.toGrayCat a (endTensor X e e' i) := by
  have h := congrArg (fun t => left ((X.toGrayCat.actLeft a).obj (endo X e j)) (halfInv X e' a) *
    right ((X.toGrayCat.actRight a).obj (endo X e' i)) (halfInv X e a) * t * halfInv X (e ⊗ e') a)
    (half_tensor' X e e' a)
  simp only [mul_assoc] at h
  rw [half_mul_halfInv, mul_one, ← mul_assoc (right _ _) (right _ _), ← map_mul, halfInv_mul_half,
    map_one, one_mul, ← mul_assoc (left _ _) (left _ _), ← map_mul, halfInv_mul_half,
    map_one, one_mul] at h
  rw [← h, halfInv, halfInv, ← mul_assoc, exchange]

theorem passLeft_tensor (e e' : E) (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l) :
    tensorLeft X.toGrayCat a (cell (actTensor X x e e').hom) *
        cell (passLeft X (e ⊗ e') a x).hom =
      right (((X.toGrayCat.left a).map x x).obj (act X x e')) (cell (passLeft X e a x).hom) *
        left (act X (X.toGrayCat.tensor a x) e) (cell (passLeft X e' a x).hom) *
        cell (actTensor X (X.toGrayCat.tensor a x) e e').hom := by
  have h := congrArg (tensorRight X.toGrayCat x) (halfInv_tensor X e e' a)
  rw [map_mul, map_mul, map_mul, halfInv, halfInv, halfInv, ← tensorLeft_tensorRight,
    tensorRight_endTensor, tensorRight_endTensor, tensorRight_actTensor] at h
  rw [cell_passLeft, cell_passLeft, cell_passLeft, h]
  refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
  · refine (mapFun_right _ _ _).trans (congrArg (fun f => right f _) ?_)
    exact X.toGrayCat.act_middle a x _
  · refine (mapFun_left _ _ _).trans (congrArg (fun f => left f _) ?_)
    exact (act_tensor X a x e).symm

theorem cross_castEnd_left {D : LinearGrayCat.{w, u} k ι} {x y : D.hom i j} (h : x = y) (p : x ⟶ x)
    {a b : D.hom j l} (f : a ⟶ b) : cross D ((castEnd h).obj p) f = cross D p f := by
  subst h; rfl

theorem passLeft_pass (e : E) (a : X.toGrayCat.hom i j) {x y : X.toGrayCat.hom j l} (p : x ⟶ y) :
    tensorLeft X.toGrayCat a (cell (pass X e p).hom) *
        left (((X.toGrayCat.left a).map x y).obj p) (cell (passLeft X e a y).hom) =
      right (((X.toGrayCat.left a).map x y).obj p) (cell (passLeft X e a x).hom) *
        cell (pass X e (((X.toGrayCat.left a).map x y).obj p)).hom := by
  have h := cross_natural_left X.toGrayCat (X.central.halfBraiding e a).inv p
  rw [cell_passLeft, cell_passLeft, cell_pass, cell_pass, tensorLeft_cross, ← cross_middle]
  exact ((congrArg (· * _) (cross_castEnd_left _ _ _)).symm.trans h.symm).trans
    (congrArg (_ * ·) (cross_castEnd_left _ _ _))

theorem half_tensorObj (e : E) (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) :
    half X e (X.toGrayCat.tensor a b) =
      tensorRight X.toGrayCat b (half X e a) * tensorLeft X.toGrayCat a (half X e b) := by
  have h := congrArg cell (X.central.tensor e a b)
  rw [cell_comp, cell_comp, cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, cell_eqToHom,
    one_mul, one_mul, mul_one] at h
  exact h

theorem halfInv_tensorObj (e : E) (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) :
    halfInv X e (X.toGrayCat.tensor a b) =
      tensorLeft X.toGrayCat a (halfInv X e b) * tensorRight X.toGrayCat b (halfInv X e a) := by
  refine left_inv_eq_right_inv (halfInv_mul_half X e _) ?_
  rw [half_tensorObj, mul_assoc, ← mul_assoc (tensorLeft _ _ _), ← map_mul, half_mul_halfInv,
    map_one, one_mul, ← map_mul, half_mul_halfInv, map_one]

theorem halfInv_unitObj (e : E) (i : ι) : halfInv X e (X.toGrayCat.unit i) = 1 := by
  have h := halfInv_tensorObj X e (X.toGrayCat.unit i) (X.toGrayCat.unit i)
  rw [X.toGrayCat.unit_tensor, tensorLeft_unit, tensorRight_unit] at h
  have h' := congrArg (half X e (X.toGrayCat.unit i) * ·) h
  rw [half_mul_halfInv, ← mul_assoc, half_mul_halfInv, one_mul] at h'
  exact h'.symm

theorem passLeft_unitObj (e : E) (x : X.toGrayCat.hom i j) :
    cell (passLeft X e (X.toGrayCat.unit i) x).hom = 1 := by
  rw [cell_passLeft]
  exact (congrArg (tensorRight X.toGrayCat x) (halfInv_unitObj X e i)).trans (map_one _)

theorem passLeft_tensorObj (e : E) (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l)
    (x : X.toGrayCat.hom l m) : cell (passLeft X e (X.toGrayCat.tensor a b) x).hom =
      tensorLeft X.toGrayCat a (cell (passLeft X e b x).hom) *
        cell (passLeft X e a (X.toGrayCat.tensor b x)).hom := by
  rw [cell_passLeft, cell_passLeft, cell_passLeft, tensorRight_tensor, tensorLeft_tensorRight,
    ← map_mul]
  exact congrArg (tensorRight X.toGrayCat x) (halfInv_tensorObj X e a b)

theorem passLeft_tensorRight (e : E) (a : X.toGrayCat.hom i j) (x : X.toGrayCat.hom j l)
    (b : X.toGrayCat.hom l m) : cell (passLeft X e a (X.toGrayCat.tensor x b)).hom =
      tensorRight X.toGrayCat b (cell (passLeft X e a x).hom) := by
  rw [cell_passLeft, cell_passLeft, tensorRight_tensor]

end FurtherProofs.RelativeProduct
