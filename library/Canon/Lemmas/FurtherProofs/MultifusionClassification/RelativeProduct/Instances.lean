/-
Equivariant 2-functors from morphisms and from tensor products with objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Equivariant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ValueWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords

/-!
# Examples of equivariant 2-functors

* `EquivariantFun.ofHom`: a morphism of linear Gray categories over a braided functor.
* `EquivariantFun.tensorRight`, `EquivariantFun.tensorLeft`: the tensor product with an object.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct valueActIso restricted)
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

namespace EquivariantFun

section

variable {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k]
  {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted t Y)

/-- A functor over `t` is equivariant over `t`. -/
def ofHom (i j : ι) : EquivariantFun t X Y i j i j where
  obj := (under Φ).obj i j
  fn := (under Φ).fn i j
  iso x e := valueActIso Φ x e
  natural x _ _ s := value_natural Φ x s
  unit x := value_unit Φ x
  tensor x e e' := value_tensor Φ x e e'
  passage e p := value_pass Φ e p

end

variable (X : CentralCat.{w, u} k ι E) {i j l : ι}

/-- Tensoring with an object on the right is equivariant. -/
def tensorRight (i : ι) (z : X.toGrayCat.hom j l) : EquivariantFun (𝟭 E) X X i j i l where
  obj x := X.toGrayCat.tensor x z
  fn := X.toGrayCat.right z
  iso x e := eqToIso (act_tensor X x z e).symm
  natural x _ _ s := by
    rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, one_mul, mul_one]
    exact tensorRight_actMap X x z s
  unit x := by
    rw [eqToIso.hom, cell_eqToHom, mul_one]
    exact (tensorRight_actUnit X x z).trans ((congrArg (_ * ·) (actMap_id X _ _)).trans
      (mul_one _)).symm
  tensor x e e' := by
    rw [eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, cell_eqToHom, map_one,
      map_one, one_mul, one_mul, mul_one]
    exact (tensorRight_actTensor X x z e e').trans ((congrArg (_ * ·) (actMap_id X _ _)).trans
      (mul_one _)).symm
  passage e p := by
    rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, map_one, map_one, one_mul, mul_one]
    exact tensorRight_pass X z e p

/-- Tensoring with an object on the left is equivariant. -/
def tensorLeft (a : X.toGrayCat.hom i j) (l : ι) : EquivariantFun (𝟭 E) X X j l i l where
  obj x := X.toGrayCat.tensor a x
  fn := X.toGrayCat.left a
  iso x e := passLeft X e a x
  natural x _ _ s := passLeft_natural X s a x
  unit x := (passLeft_unit X a x).trans ((congrArg (_ * ·) (actMap_id X _ _)).trans
    (mul_one _)).symm
  tensor x e e' := (passLeft_tensor X e e' a x).trans ((congrArg (_ * ·) (actMap_id X _ _)).trans
    (mul_one _)).symm
  passage e p := passLeft_pass X e a p

end EquivariantFun

end FurtherProofs.RelativeProduct
