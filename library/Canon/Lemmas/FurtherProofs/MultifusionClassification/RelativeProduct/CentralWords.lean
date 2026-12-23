/-
The action of a braided category on a linear Gray category in words of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Diagram
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal

/-!
# The action of a braided category in words

Let `X` be a linear Gray category with a central functor of a braided category `E`.  Every object
`x` of `X` gets a functor `act X x` from `E` to its endomorphisms, and its values commute with the
1-morphisms.  The laws are written as equations between elements of the universal monoids of
2-morphisms.

* `act`, `actMap`: the action on an object.
* `actTensor`, `actUnit`: the action of tensor products and of the unit.
* `pass`: the passage of an object of `E` past a 1-morphism.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open CoherentSections (mul_swap)
open MultifusionClassification (centralAct)

variable {k : Type w} [Field k]

theorem left_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (p : a ⟶ a) :
    left ((castEnd h).obj p) = left p := by
  subst h; rfl

theorem right_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (p : a ⟶ a) :
    right ((castEnd h).obj p) = right p := by
  subst h; rfl

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j l m : ι}

instance (x : X.toGrayCat.hom i j) : (centralAct X x).Monoidal :=
  inferInstanceAs (X.central.fn i ⋙ X.toGrayCat.actRight x).Monoidal

/-- The action of an object of `E` on an object. -/
abbrev act (x : X.toGrayCat.hom i j) (e : E) : x ⟶ x := (centralAct X x).obj e

/-- The element of the action of a morphism of `E`. -/
def actMap (x : X.toGrayCat.hom i j) {e e' : E} (s : e ⟶ e') : Cells (X.toGrayCat.hom i j) :=
  cell ((centralAct X x).map s)

/-- The passage of an object of `E` past a 1-morphism. -/
def pass (e : E) {x y : X.toGrayCat.hom i j} (p : x ⟶ y) : act X x e ≫ p ≅ p ≫ act X y e :=
  X.toGrayCat.swapRight ((X.central.fn i).obj e) p

theorem left_act (x : X.toGrayCat.hom i j) (e : E) : left (act X x e) =
    left (((X.toGrayCat.right x).map _ _).obj ((X.central.fn i).obj e)) := left_castEnd _ _

theorem right_act (x : X.toGrayCat.hom i j) (e : E) : right (act X x e) =
    right (((X.toGrayCat.right x).map _ _).obj ((X.central.fn i).obj e)) := right_castEnd _ _

theorem actMap_eq (x : X.toGrayCat.hom i j) {e e' : E} (s : e ⟶ e') : actMap X x s =
    tensorRight X.toGrayCat x (cell ((X.central.fn i).map s)) := cell_castEnd _ _

theorem cell_pass (e : E) {x y : X.toGrayCat.hom i j} (p : x ⟶ y) :
    cell (pass X e p).hom = cross X.toGrayCat ((X.central.fn i).obj e) p :=
  cell_castSquare _ _ _ _

open MonoidalCategory (tensorObj tensorUnit)
open scoped MonoidalCategory

section Pass

variable {e e' : E} {x y z : X.toGrayCat.hom i j}

theorem pass_natural (e : E) {p q : x ⟶ y} (η : p ⟶ q) :
    left (act X x e) (cell η) * cell (pass X e q).hom =
      cell (pass X e p).hom * right (act X y e) (cell η) := by
  have h := cross_natural_right X.toGrayCat ((X.central.fn i).obj e) η
  rwa [tensorLeft_unit, ← left_act, ← right_act, ← cell_pass, ← cell_pass] at h

theorem unit_obj {D : LinearGrayCat.{w, u} k ι} {x y : D.hom i j} (p : x ⟶ y) :
    left (((D.left (D.unit i)).map x y).obj p) = left p :=
  left_heq (D.unit_tensor x) (D.unit_tensor y)
    (heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) p)

theorem unit_obj' {D : LinearGrayCat.{w, u} k ι} {x y : D.hom i j} (p : x ⟶ y) :
    right (((D.left (D.unit i)).map x y).obj p) = right p :=
  right_heq (D.unit_tensor x) (D.unit_tensor y)
    (heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) p)

theorem actMap_pass (s : e ⟶ e') (p : x ⟶ y) :
    right p (actMap X x s) * cell (pass X e' p).hom =
      cell (pass X e p).hom * left p (actMap X y s) := by
  have h := cross_natural_left X.toGrayCat ((X.central.fn i).map s) p
  rwa [unit_obj, unit_obj', ← actMap_eq, ← actMap_eq, ← cell_pass, ← cell_pass] at h

theorem pass_comp (e : E) (p : x ⟶ y) (q : y ⟶ z) : cell (pass X e (p ≫ q)).hom =
    right q (cell (pass X e p).hom) * left p (cell (pass X e q).hom) := by
  have h := cross_comp_right X.toGrayCat ((X.central.fn i).obj e) p q
  rwa [unit_obj, unit_obj', ← cell_pass, ← cell_pass, ← cell_pass] at h

theorem pass_id (e : E) (x : X.toGrayCat.hom i j) : cell (pass X e (𝟙 x)).hom = 1 := by
  rw [cell_pass, cross_id_right]

/-! ### Monoidality -/

open MonoidalCategory in
/-- The action of a tensor product is the composite of the actions. -/
def actTensor (x : X.toGrayCat.hom i j) (e e' : E) :
    act X x e ≫ act X x e' ≅ act X x (e ⊗ e') := Functor.Monoidal.μIso (centralAct X x) e e'

open MonoidalCategory in
/-- The unit acts as the identity. -/
def actUnit (x : X.toGrayCat.hom i j) : 𝟙 x ≅ act X x (𝟙_ E) :=
  Functor.Monoidal.εIso (centralAct X x)

theorem cell_actTensor (x : X.toGrayCat.hom i j) (e e' : E) :
    cell (actTensor X x e e').hom = tensorRight X.toGrayCat x
      (cell (f := (X.central.fn i).obj e ≫ (X.central.fn i).obj e')
        (Functor.LaxMonoidal.μ (X.central.fn i) e e')) := by
  refine (congrArg cell (Functor.LaxMonoidal.comp_μ (X.central.fn i) (X.toGrayCat.actRight x)
    e e')).trans ?_
  rw [cell_comp]
  exact (congrArg₂ (· * ·) (cell_eqToHom (X.toGrayCat.actRight_comp x _ _).symm)
    (cell_castEnd _ _)).trans (one_mul _)

theorem cell_actUnit (x : X.toGrayCat.hom i j) :
    cell (actUnit X x).hom = tensorRight X.toGrayCat x
      (cell (f := 𝟙 (X.toGrayCat.unit i)) (Functor.LaxMonoidal.ε (X.central.fn i))) := by
  refine (congrArg cell (Functor.LaxMonoidal.comp_ε (X.central.fn i)
    (X.toGrayCat.actRight x))).trans ?_
  rw [cell_comp]
  exact (congrArg₂ (· * ·) (cell_eqToHom ((congrArg (castEnd _).obj
    ((X.toGrayCat.right x).map_id _)).trans (castEnd_id _)).symm) (cell_castEnd _ _)).trans
      (one_mul _)

theorem pass_tensor (e e' : E) (p : x ⟶ y) :
    right p (cell (actTensor X x e e').hom) * cell (pass X (e ⊗ e') p).hom =
      left (act X x e) (cell (pass X e' p).hom) * right (act X y e') (cell (pass X e p).hom) *
        left p (cell (actTensor X y e e').hom) := by
  have h := cross_natural_left X.toGrayCat (f := (X.central.fn i).obj e ≫ (X.central.fn i).obj e')
    (Functor.LaxMonoidal.μ (X.central.fn i) e e') p
  rwa [unit_obj, unit_obj', cross_comp_left, ← cell_actTensor, ← cell_actTensor, ← left_act,
    ← right_act, ← cell_pass, ← cell_pass, ← cell_pass] at h

theorem pass_unit (p : x ⟶ y) :
    right p (cell (actUnit X x).hom) * cell (pass X (𝟙_ E) p).hom =
      left p (cell (actUnit X y).hom) := by
  have h := cross_natural_left X.toGrayCat (f := 𝟙 (X.toGrayCat.unit i))
    (Functor.LaxMonoidal.ε (X.central.fn i)) p
  rwa [unit_obj, unit_obj', cross_id_left, one_mul, ← cell_actUnit, ← cell_actUnit,
    ← cell_pass] at h

theorem actTensor_natural {e₁ e₂ e₁' e₂' : E} (s : e₁ ⟶ e₂) (s' : e₁' ⟶ e₂')
    (x : X.toGrayCat.hom i j) :
    right (act X x e₁') (actMap X x s) * left (act X x e₂) (actMap X x s') *
        cell (actTensor X x e₂ e₂').hom =
      cell (actTensor X x e₁ e₁').hom * actMap X x (s ⊗ₘ s') := by
  rw [actMap, actMap, right_cell, left_cell, ← cell_comp, ← cell_comp, actMap, ← cell_comp]
  refine congrArg cell ?_
  have h := Functor.LaxMonoidal.μ_natural (centralAct X x) s s'
  rwa [MonoidalCategory.tensorHom_def] at h

theorem actTensor_assoc (e e' e'' : E) (x : X.toGrayCat.hom i j) :
    right (act X x e'') (cell (actTensor X x e e').hom) *
        cell (actTensor X x (e ⊗ e') e'').hom * actMap X x (α_ e e' e'').hom =
      left (act X x e) (cell (actTensor X x e' e'').hom) *
        cell (actTensor X x e (e' ⊗ e'')).hom := by
  rw [right_cell, left_cell, actMap, ← cell_comp, ← cell_comp, ← cell_comp]
  have h := congrArg cell (Functor.LaxMonoidal.associativity (centralAct X x) e e' e'')
  refine (congrArg cell (Category.assoc _ _ _)).trans (h.trans ?_)
  rw [cell_comp]
  exact (congrArg (· * _) (cell_associator_hom _ _ _)).trans (one_mul _)

theorem actUnit_left (e : E) (x : X.toGrayCat.hom i j) :
    right (act X x e) (cell (actUnit X x).hom) * cell (actTensor X x (𝟙_ E) e).hom *
      actMap X x (λ_ e).hom = 1 := by
  rw [right_cell, actMap, ← cell_comp, ← cell_comp]
  have h := congrArg cell (Functor.LaxMonoidal.left_unitality (centralAct X x) e)
  exact (congrArg cell (Category.assoc _ _ _)).trans (h.symm.trans (cell_leftUnitor_hom _))

theorem actUnit_right (e : E) (x : X.toGrayCat.hom i j) :
    left (act X x e) (cell (actUnit X x).hom) * cell (actTensor X x e (𝟙_ E)).hom *
      actMap X x (ρ_ e).hom = 1 := by
  rw [left_cell, actMap, ← cell_comp, ← cell_comp]
  have h := congrArg cell (Functor.LaxMonoidal.right_unitality (centralAct X x) e)
  exact (congrArg cell (Category.assoc _ _ _)).trans (h.symm.trans (cell_rightUnitor_hom _))

/-- 2-morphisms that are equal with their ends have the same element. -/
theorem cell_of_cell' {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : MultifusionClassification.cell η = MultifusionClassification.cell η') :
    cell η = cell η' := by
  cases h; rfl

theorem cell_braiding (e : E) (z : X.toGrayCat.EndUnit i) :
    cell (f := (X.central.fn i).obj e ≫ z) (g := z ≫ (X.central.fn i).obj e)
      (β_ ((X.central.fn i).obj e) z).hom = cross X.toGrayCat ((X.central.fn i).obj e) z :=
  cell_of_cell' ((MultifusionClassification.CentralEnd.cell_braiding_hom _ _).trans
    (MultifusionClassification.CentralEnd.crossInv_app (X.central.obj e) z))

theorem cross_castEnd {D : LinearGrayCat.{w, u} k ι} {x y : D.hom j l} (h : x = y) (p : x ⟶ x)
    {a b : D.hom i j} (f : a ⟶ b) : cross D f ((castEnd h).obj p) = cross D f p := by
  subst h; rfl

theorem pass_act (e e' : E) (x : X.toGrayCat.hom i j) :
    cell (pass X e (act X x e')).hom * cell (actTensor X x e' e).hom =
      cell (actTensor X x e e').hom * actMap X x (β_ e e').hom := by
  have h : cell (f := (X.central.fn i).obj e ≫ (X.central.fn i).obj e')
      (Functor.LaxMonoidal.μ (X.central.fn i) e e') * cell ((X.central.fn i).map (β_ e e').hom) =
        cross X.toGrayCat ((X.central.fn i).obj e) ((X.central.fn i).obj e') *
          cell (f := (X.central.fn i).obj e' ≫ (X.central.fn i).obj e)
            (Functor.LaxMonoidal.μ (X.central.fn i) e' e) := by
    rw [← cell_braiding, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxBraided.braided (F := X.central.fn i) e e')
  rw [cell_pass, cell_actTensor, cell_actTensor, actMap_eq, ← map_mul, h, map_mul,
    tensorRight_cross]
  exact congrArg (· * _) (cross_castEnd _ _ _)

/-! ### Inverses -/

theorem cell_hom_inv {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (φ : f ≅ g) :
    cell φ.hom * cell φ.inv = 1 := by
  rw [← cell_comp, φ.hom_inv_id, cell_id]

theorem cell_inv_hom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (φ : f ≅ g) :
    cell φ.inv * cell φ.hom = 1 := by
  rw [← cell_comp, φ.inv_hom_id, cell_id]

theorem map_hom_inv {B B' : Type*} [Bicategory B] [Bicategory B'] (Φ : Cells B →* Cells B')
    {a b : B} {f g : a ⟶ b} (φ : f ≅ g) : Φ (cell φ.hom) * Φ (cell φ.inv) = 1 := by
  rw [← map_mul, cell_hom_inv, map_one]

theorem map_inv_hom {B B' : Type*} [Bicategory B] [Bicategory B'] (Φ : Cells B →* Cells B')
    {a b : B} {f g : a ⟶ b} (φ : f ≅ g) : Φ (cell φ.inv) * Φ (cell φ.hom) = 1 := by
  rw [← map_mul, cell_inv_hom, map_one]

/-- Equal elements have equal inverses. -/
theorem inv_eq_inv {M : Type*} [Monoid M] {a a' b b' : M} (h : a = b) (ha : a * a' = 1)
    (hb : b' * b = 1) : a' = b' := by
  rw [← one_mul a', ← hb, mul_assoc, ← h, ha, mul_one]

theorem inv_mul_mul {M : Type*} [Monoid M] {a a' b b' : M} (ha : a' * a = 1) (hb : b' * b = 1) :
    b' * a' * (a * b) = 1 := by
  rw [mul_assoc, ← mul_assoc a', ha, one_mul, hb]

theorem actTensor_inv_natural {e₁ e₂ e₁' e₂' : E} (s : e₁ ⟶ e₂) (s' : e₁' ⟶ e₂')
    (x : X.toGrayCat.hom i j) :
    actMap X x (s ⊗ₘ s') * cell (actTensor X x e₂ e₂').inv =
      cell (actTensor X x e₁ e₁').inv *
        (right (act X x e₁') (actMap X x s) * left (act X x e₂) (actMap X x s')) :=
  (mul_swap (actTensor_natural X s s' x).symm (cell_inv_hom _) (cell_hom_inv _)).symm

theorem pass_tensor_inv (e e' : E) (p : x ⟶ y) :
    right p (cell (actTensor X x e e').inv) * (left (act X x e) (cell (pass X e' p).hom) *
        right (act X y e') (cell (pass X e p).hom)) =
      cell (pass X (e ⊗ e') p).hom * left p (cell (actTensor X y e e').inv) :=
  mul_swap (pass_tensor X e e' p) (map_inv_hom _ _) (map_hom_inv _ _)

theorem pass_unit_inv (p : x ⟶ y) :
    cell (pass X (𝟙_ E) p).hom * left p (cell (actUnit X y).inv) =
      right p (cell (actUnit X x).inv) :=
  (mul_swap ((pass_unit X p).trans (one_mul _).symm) (map_inv_hom _ _)
    (map_hom_inv _ _)).symm.trans (mul_one _)

theorem pass_act_inv (e e' : E) (x : X.toGrayCat.hom i j) :
    cell (actTensor X x e e').inv * cell (pass X e (act X x e')).hom =
      actMap X x (β_ e e').hom * cell (actTensor X x e' e).inv :=
  mul_swap (pass_act X e e' x).symm (cell_inv_hom _) (cell_hom_inv _)

theorem actUnit_left_inv (e : E) (x : X.toGrayCat.hom i j) :
    cell (actTensor X x (𝟙_ E) e).inv * right (act X x e) (cell (actUnit X x).inv) =
      actMap X x (λ_ e).hom := by
  have h := mul_swap ((actUnit_left X e x).trans (one_mul _).symm)
    (inv_mul_mul (map_inv_hom (right (act X x e)) (actUnit X x))
      (cell_inv_hom (actTensor X x (𝟙_ E) e))) (one_mul 1)
  rwa [mul_one, mul_one] at h

theorem actUnit_right_inv (e : E) (x : X.toGrayCat.hom i j) :
    cell (actTensor X x e (𝟙_ E)).inv * left (act X x e) (cell (actUnit X x).inv) =
      actMap X x (ρ_ e).hom := by
  have h := mul_swap ((actUnit_right X e x).trans (one_mul _).symm)
    (inv_mul_mul (map_inv_hom (left (act X x e)) (actUnit X x))
      (cell_inv_hom (actTensor X x e (𝟙_ E)))) (one_mul 1)
  rwa [mul_one, mul_one] at h

theorem actTensor_inv_assoc (e e' e'' : E) (x : X.toGrayCat.hom i j) :
    actMap X x (α_ e e' e'').hom * (cell (actTensor X x e (e' ⊗ e'')).inv *
        left (act X x e) (cell (actTensor X x e' e'').inv)) =
      cell (actTensor X x (e ⊗ e') e'').inv *
        right (act X x e'') (cell (actTensor X x e e').inv) := by
  have h := mul_swap ((actTensor_assoc X e e' e'' x).trans (one_mul _).symm)
    (inv_mul_mul (map_inv_hom (right (act X x e'')) (actTensor X x e e'))
      (cell_inv_hom (actTensor X x (e ⊗ e') e'')))
    (inv_mul_mul (cell_hom_inv (actTensor X x e (e' ⊗ e'')))
      (map_hom_inv (left (act X x e)) (actTensor X x e' e'')))
  rw [mul_one] at h
  exact h.symm

end Pass

theorem actMap_comp (x : X.toGrayCat.hom i j) {e e' e'' : E} (s : e ⟶ e') (t : e' ⟶ e'') :
    actMap X x (s ≫ t) = actMap X x s * actMap X x t := by
  rw [actMap, CategoryTheory.Functor.map_comp, cell_comp]; rfl

theorem actMap_id (x : X.toGrayCat.hom i j) (e : E) : actMap X x (𝟙 e) = 1 := by
  rw [actMap, CategoryTheory.Functor.map_id, cell_id]

/-- The values of a central functor braid symmetrically. -/
theorem actMap_braiding (x : X.toGrayCat.hom i j) (e e' : E) :
    actMap X x (β_ e e').hom * actMap X x (β_ e' e).hom = 1 := by
  have h : (X.central.fn i).map ((β_ e e').hom ≫ (β_ e' e).hom) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_comp, Functor.map_braiding, Functor.map_braiding]
    have h := (X.central.obj e).mugerCenter_app i ((X.central.fn i).obj e') trivial
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact (congrArg (Functor.OplaxMonoidal.δ (X.central.fn i) e e' ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _)))).trans
        (Functor.Monoidal.δ_μ _ _ _)
  rw [← actMap_comp, actMap_eq, h]
  exact (congrArg _ (cell_id _)).trans (map_one _)

/-! ### Tensor products with objects -/

section Tensor

variable {e e' : E} (x : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l)

theorem act_tensor (e : E) : act X (X.toGrayCat.tensor x b) e =
    ((X.toGrayCat.right b).map x x).obj (act X x e) := X.toGrayCat.actRight_tensor x b _

theorem tensorRight_actMap (s : e ⟶ e') : tensorRight X.toGrayCat b (actMap X x s) =
    actMap X (X.toGrayCat.tensor x b) s := by
  rw [actMap_eq, actMap_eq, tensorRight_tensor]

theorem tensorRight_actTensor (e e' : E) :
    tensorRight X.toGrayCat b (cell (actTensor X x e e').hom) =
      cell (actTensor X (X.toGrayCat.tensor x b) e e').hom := by
  rw [cell_actTensor, cell_actTensor, tensorRight_tensor]

theorem tensorRight_actUnit : tensorRight X.toGrayCat b (cell (actUnit X x).hom) =
    cell (actUnit X (X.toGrayCat.tensor x b)).hom := by
  rw [cell_actUnit, cell_actUnit, tensorRight_tensor]

theorem tensorRight_pass (e : E) {x y : X.toGrayCat.hom i j} (p : x ⟶ y) :
    tensorRight X.toGrayCat b (cell (pass X e p).hom) =
      cell (pass X e (((X.toGrayCat.right b).map x y).obj p)).hom := by
  rw [cell_pass, cell_pass, tensorRight_cross]

theorem left_act_tensor (e : E) : left (act X (X.toGrayCat.tensor x b) e) =
    left (((X.toGrayCat.right b).map x x).obj (act X x e)) :=
  congrArg (fun f => left f) (act_tensor X x b e)

theorem right_act_tensor (e : E) : right (act X (X.toGrayCat.tensor x b) e) =
    right (((X.toGrayCat.right b).map x x).obj (act X x e)) :=
  congrArg (fun f => right f) (act_tensor X x b e)

end Tensor

end FurtherProofs.RelativeProduct
