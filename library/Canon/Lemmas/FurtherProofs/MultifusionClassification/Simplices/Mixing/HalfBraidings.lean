/-
Half-braidings along a morphism of linear Gray categories with central functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Half-braidings along a morphism

A morphism `Ψ : X ⟶ Y` of linear Gray categories over `E` carries the values of the central functor
of `X` to endomorphisms of units of `Y` that are isomorphic to the values of the central functor of
`Y`.  So they pass the objects of `Y`.

## Main definitions

* `FurtherProofs.Cells.halfAlong`: the half-braidings of the images past the objects of `Y`.

## Main results

* `FurtherProofs.Cells.halfAlong_natural`, `FurtherProofs.Cells.halfAlong_hom`: naturality.
* `FurtherProofs.Cells.halfAlong_tensor`, `FurtherProofs.Cells.halfAlong_obj_tensor`,
  `FurtherProofs.Cells.halfAlong_mul`: tensor products.
* `FurtherProofs.Cells.cell_halfAlong_comp`: composites of morphisms.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion LinearTwoCat MonoidalCategory

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι : Type}

section

variable (D : LinearGrayCat.{w, u} k ι) {i j : ι} {z z' : D.EndUnit i} (η : z ⟶ z')
  {x y : D.hom i j}

/-- The interchange with an endomorphism of a unit is natural in it. -/
theorem cross_natural_unit (f : x ⟶ y) : right f (tensorRight D x (cell η)) * cross D z' f =
    cross D z f * left f (tensorRight D y (cell η)) := by
  have h := heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) f
  have h' := cross_natural_left D η f
  rwa [right_heq (D.unit_tensor x) (D.unit_tensor y) h,
    left_heq (D.unit_tensor x) (D.unit_tensor y) h] at h'

/-- The action on the right respects tensor products of endomorphisms of a unit. -/
theorem tensorRight_right (y : D.EndUnit i) : tensorRight D x (right y (cell η)) =
    right ((D.actRight x).obj y) (tensorRight D x (cell η)) := by
  have (c : D.hom i j) (h : D.tensor (D.unit i) x = c) : tensorRight D x (right y (cell η)) =
      right ((castEnd h).obj (((D.right x).map _ _).obj y)) (tensorRight D x (cell η)) := by
    subst h; exact mapFun_right (D.right x) y η
  exact this x (D.unit_tensor x)

/-- The action on the right respects tensor products of endomorphisms of a unit. -/
theorem tensorRight_left (y : D.EndUnit i) : tensorRight D x (left y (cell η)) =
    left ((D.actRight x).obj y) (tensorRight D x (cell η)) := by
  have (c : D.hom i j) (h : D.tensor (D.unit i) x = c) : tensorRight D x (left y (cell η)) =
      left ((castEnd h).obj (((D.right x).map _ _).obj y)) (tensorRight D x (cell η)) := by
    subst h; exact mapFun_left (D.right x) y η
  exact this x (D.unit_tensor x)

end

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y) {i j l : ι} (e : E)

/-- The half-braiding past an object of the target of the images of the values of the central
functor. -/
def halfAlong (x : Y.toGrayCat.hom i j) :
    (Y.toGrayCat.actRight x).obj ((Ψ.functor.endMap i).obj ((X.central.fn i).obj e)) ≅
      (Y.toGrayCat.actLeft x).obj ((Y.central.fn j).obj e) :=
  (Y.toGrayCat.actRight x).mapIso (compatIso Ψ i e) ≪≫ Y.central.halfBraiding e x

/-- The element of the half-braiding along a morphism. -/
theorem cell_halfAlong (x : Y.toGrayCat.hom i j) : cell (halfAlong Ψ e x).hom =
    tensorRight Y.toGrayCat x (cell (compatIso Ψ i e).hom) *
      cell (Y.central.halfBraiding e x).hom := by
  rw [halfAlong, Iso.trans_hom, cell_comp, Functor.mapIso_hom, cell_actRight]

/-- The half-braidings along a composite morphism. -/
theorem cell_halfAlong_comp {Z : CentralCat.{w, u} k ι E} (Θ : Y ⟶ Z) (x : Z.toGrayCat.hom i j) :
    cell (halfAlong (Ψ ≫ Θ) e x).hom =
      tensorRight Z.toGrayCat x (mapFun (Θ.functor.fn i i) (cell (compatIso Ψ i e).hom)) *
        cell (halfAlong Θ e x).hom := by
  rw [cell_halfAlong, cell_halfAlong, cell_compatIso_comp, map_mul, mul_assoc]

/-- The half-braidings are natural in the object. -/
theorem halfAlong_natural {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) :
    right f (cell (halfAlong Ψ e x).hom) * crossInv Y.toGrayCat f ((Y.central.fn j).obj e) =
      cross Y.toGrayCat (((Ψ.functor.fn i i).map _ _).obj ((X.central.fn i).obj e)) f *
        left f (cell (halfAlong Ψ e y).hom) := by
  have h : right f (cell (Y.central.halfBraiding e x).hom) *
      crossInv Y.toGrayCat f ((Y.central.fn j).obj e) = _ :=
    (centralCore Y.central).half_natural e f
  have h' {a b : Y.toGrayCat.hom i i} (h : a = b) (p : a ⟶ a) :
      cross Y.toGrayCat ((castEnd h).obj p) f = cross Y.toGrayCat p f := by
    subst h; rfl
  rw [cell_halfAlong, cell_halfAlong, map_mul, map_mul, mul_assoc, h, ← mul_assoc, ← mul_assoc,
    ← h' (Ψ.functor.obj_unit i)]
  exact congrArg (· * _) (cross_natural_unit Y.toGrayCat (compatIso Ψ i e).hom f)

/-- The half-braiding past a tensor product of two objects of the target. -/
theorem halfAlong_tensor (x : Y.toGrayCat.hom i j) (y : Y.toGrayCat.hom j l) :
    cell (halfAlong Ψ e (Y.toGrayCat.tensor x y)).hom =
      tensorRight Y.toGrayCat y (cell (halfAlong Ψ e x).hom) *
        tensorLeft Y.toGrayCat x (cell (Y.central.halfBraiding e y).hom) := by
  rw [cell_halfAlong, cell_halfAlong, tensorRight_tensor, map_mul, mul_assoc]
  exact congrArg (_ * ·) ((centralCore Y.central).half_tensor e x y)

/-- The half-braiding past a tensor product with the image of an object. -/
theorem halfAlong_obj_tensor (x : X.toGrayCat.hom i j) (y : Y.toGrayCat.hom j l) :
    cell (halfAlong Ψ e (Y.toGrayCat.tensor (Ψ.functor.obj i j x) y)).hom =
      tensorRight Y.toGrayCat y (mapFun (Ψ.functor.fn i j)
        (cell (X.central.halfBraiding e x).hom)) *
        tensorLeft Y.toGrayCat (Ψ.functor.obj i j x) (cell (halfAlong Ψ e y).hom) := by
  rw [halfAlong_tensor, cell_halfAlong, cell_halfAlong, ← compatIso_half, map_mul, map_mul,
    tensorLeft_tensorRight, mul_assoc]

/-- The half-braidings are natural in the object of `E`. -/
theorem halfAlong_hom {e e' : E} (a : e ⟶ e') (x : Y.toGrayCat.hom i j) :
    tensorRight Y.toGrayCat x (mapFun (Ψ.functor.fn i i) (cell ((X.central.fn i).map a))) *
        cell (halfAlong Ψ e' x).hom =
      cell (halfAlong Ψ e x).hom * tensorLeft Y.toGrayCat x (cell ((Y.central.fn j).map a)) := by
  rw [cell_halfAlong, cell_halfAlong, ← mul_assoc, ← map_mul, compatIso_natural, map_mul,
    mul_assoc, mul_assoc]
  exact congrArg (_ * ·) ((centralCore Y.central).half_hom a x)

/-- The half-braidings are monoidal in the object of `E`. -/
theorem halfAlong_mul (e e' : E) (x : Y.toGrayCat.hom i j) :
    tensorRight Y.toGrayCat x (mapFun (Ψ.functor.fn i i) (cell (mulIso X.central i e e').hom)) *
        cell (halfAlong Ψ (e ⊗ e') x).hom =
      right ((Y.toGrayCat.actRight x).obj ((Ψ.functor.endMap i).obj ((X.central.fn i).obj e')))
          (cell (halfAlong Ψ e x).hom) *
        left ((Y.toGrayCat.actLeft x).obj ((Y.central.fn j).obj e)) (cell (halfAlong Ψ e' x).hom) *
          tensorLeft Y.toGrayCat x (cell (mulIso Y.central j e e').hom) := by
  have h : tensorRight Y.toGrayCat x (cell (mulIso Y.central i e e').hom) *
      cell (Y.central.halfBraiding (e ⊗ e') x).hom = _ := (centralCore Y.central).half_mul e e' x
  have h' := exchange (Y.central.halfBraiding e x).hom
    ((Y.toGrayCat.actRight x).map (compatIso Ψ i e').hom)
  rw [cell_actRight] at h'
  rw [cell_halfAlong, cell_halfAlong, cell_halfAlong, ← mul_assoc, ← map_mul, compatIso_mul,
    map_mul, map_mul, mul_assoc, h, tensorRight_right, tensorRight_left, map_mul, map_mul]
  simp only [mul_assoc]
  exact congrArg (_ * ·)
    ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) h').trans (mul_assoc _ _ _)))

end FurtherProofs.Cells
