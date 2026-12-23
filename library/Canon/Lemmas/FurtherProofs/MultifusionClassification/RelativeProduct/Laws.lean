/-
Laws between equivariant tensor products with objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Instances
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Squares

/-!
# Tensor products with units and with tensor products

The identity is an equivariant 2-functor, and the equivariant tensor products with objects satisfy
the laws of a linear Gray category.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j l m : ι}

theorem mapFun_id {B : LinearTwoCat.{w, u} k} (a : Cells B) : mapFun (LinearTwoFun.id B) a = a := by
  have h : mapFun (LinearTwoFun.id B) = MonoidHom.id _ := hom_ext fun _ => rfl
  exact DFunLike.congr_fun h a

namespace EquivariantFun

private theorem id_obj (x : X.toGrayCat.hom i j) (e : E) :
    ((LinearTwoFun.id _).map x x).obj (act X x e) = act X x ((𝟭 E).obj e) := rfl

/-- The identity is equivariant. -/
def id (i j : ι) : EquivariantFun (𝟭 E) X X i j i j where
  obj x := x
  fn := LinearTwoFun.id _
  iso x e := eqToIso (id_obj X x e)
  natural x _ _ s := by
    rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, one_mul, mul_one]
    exact mapFun_id _
  unit x := by
    rw [eqToIso.hom, cell_eqToHom, mul_one]
    exact (mapFun_id _).trans ((congrArg (_ * ·) (actMap_id X _ _)).trans (mul_one _)).symm
  tensor x e e' := by
    rw [eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, cell_eqToHom, map_one,
      map_one, one_mul, one_mul, mul_one]
    exact (mapFun_id _).trans ((congrArg (_ * ·) (actMap_id X _ _)).trans (mul_one _)).symm
  passage e p := by
    rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, map_one, map_one, one_mul, mul_one]
    exact mapFun_id _

theorem cell_id_iso (x : X.toGrayCat.hom i j) (e : E) : cell ((id X i j).iso x e).hom = 1 := by
  rw [id, eqToIso.hom, cell_eqToHom]

theorem cell_id_iso_inv (x : X.toGrayCat.hom i j) (e : E) :
    cell ((id X i j).iso x e).inv = 1 := by
  rw [id, eqToIso.inv, cell_eqToHom]

theorem cell_tensorRight_iso (x : X.toGrayCat.hom i j) (z : X.toGrayCat.hom j l) (e : E) :
    cell ((tensorRight X i z).iso x e).hom = 1 := by
  rw [tensorRight, eqToIso.hom, cell_eqToHom]

theorem cell_tensorRight_iso_inv (x : X.toGrayCat.hom i j) (z : X.toGrayCat.hom j l) (e : E) :
    cell ((tensorRight X i z).iso x e).inv = 1 := by
  rw [tensorRight, eqToIso.inv, cell_eqToHom]

theorem actMap_refl (x : X.toGrayCat.hom i j) (e : E) : actMap X x (Iso.refl e).hom = 1 :=
  actMap_id X x e

theorem commutes_left_unit (i j : ι) : (tensorLeft X (X.toGrayCat.unit i) j).Commutes (id X i j)
    (id X i j) (id X i j) (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_functor (X.toGrayCat.unit_tensor _) (X.toGrayCat.unit_tensor _)
    (X.toGrayCat.left_unit _ _) α
  iso x e := by
    have h : cell ((tensorLeft X (X.toGrayCat.unit i) j).iso x e).hom = 1 := passLeft_unitObj X e x
    rw [h, cell_id_iso, cell_id_iso, cell_id_iso, map_one, actMap_refl, mul_one]

theorem commutes_right_unit (i j : ι) : (tensorRight X i (X.toGrayCat.unit j)).Commutes (id X i j)
    (id X i j) (id X i j) (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_functor (X.toGrayCat.tensor_unit _) (X.toGrayCat.tensor_unit _)
    (X.toGrayCat.right_unit _ _) α
  iso x e := by
    rw [cell_tensorRight_iso, cell_id_iso, cell_id_iso, cell_id_iso, map_one, actMap_refl, mul_one]

theorem commutes_left_tensor (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) (m : ι) :
    (tensorLeft X b m).Commutes (tensorLeft X a m) (tensorLeft X (X.toGrayCat.tensor a b) m)
      (id X i m) (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_left_tensor X.toGrayCat a b α
  iso x e := by
    have h : cell ((tensorLeft X (X.toGrayCat.tensor a b) m).iso x e).hom = _ :=
      passLeft_tensorObj X e a b x
    rw [cell_id_iso, h, actMap_refl, mul_one, mul_one]
    exact (mapFun_id _).symm

theorem commutes_right_tensor (a : X.toGrayCat.hom j l) (b : X.toGrayCat.hom l m) (i : ι) :
    (tensorRight X i a).Commutes (tensorRight X i b) (tensorRight X i (X.toGrayCat.tensor a b))
      (id X i m) (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_right_tensor X.toGrayCat a b α
  iso x e := by
    rw [cell_tensorRight_iso, cell_tensorRight_iso, cell_tensorRight_iso, cell_id_iso, map_one,
      map_one, actMap_refl, mul_one]

theorem commutes_left_right (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom l m) :
    (tensorRight X j b).Commutes (tensorLeft X a m) (tensorLeft X a l) (tensorRight X i b)
      (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_left_right X.toGrayCat a b α
  iso x e := by
    have h : cell ((tensorLeft X a m).iso ((tensorRight X j b).obj x) ((𝟭 E).obj e)).hom = _ :=
      passLeft_tensorRight X e a x b
    rw [cell_tensorRight_iso, cell_tensorRight_iso, h, actMap_refl, map_one, one_mul, mul_one,
      mul_one]
    rfl

end EquivariantFun

variable {X} {D : CentralCat.{w, u} k ι E}

theorem PureTensor.moves_map_id {P Q : Pair X D i j} {p q : PairHom P Q} (a : PureTensor p q) :
    (a.map (EquivariantFun.id X i j) (EquivariantFun.id D i j)).Moves a := by
  have h₁ : cell (a.map (EquivariantFun.id X i j) (EquivariantFun.id D i j)).fst = cell a.fst := by
    rw [cell_map_fst, EquivariantFun.cell_id_iso, map_one, mul_one]
    exact mapFun_id _
  have h₂ : cell (a.map (EquivariantFun.id X i j) (EquivariantFun.id D i j)).snd = cell a.snd := by
    rw [cell_map_snd, EquivariantFun.cell_id_iso_inv, map_one, one_mul]
    exact mapFun_id _
  refine ⟨𝟙 a.coeff, ?_, ?_⟩
  · exact (congrArg₂ (· * ·) h₁ ((congrArg (left _) (actMap_id X _ _)).trans
      (map_one _))).trans (mul_one _)
  · exact (congrArg₂ (· * ·) ((congrArg (right _) (actMap_id D _ _)).trans
      (map_one _)) rfl).trans ((one_mul _).trans h₂.symm)

end FurtherProofs.RelativeProduct
