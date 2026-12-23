/-
Functors of relative tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Product

/-!
# Functors of relative tensor products

Two morphisms of linear Gray categories over a braided functor `t` give a functor between the
relative tensor products, `mapProduct`.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)
open GrayCategories (arr cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v'} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k] {i j l : ι}

namespace EquivariantFun

variable {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted t Y)

theorem value_tensorObj (x : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) (e : E) :
    value Φ (X.toGrayCat.tensor x b) e =
      Cells.tensorRight Y.toGrayCat ((under Φ).obj j l b) (value Φ x e) := by
  rw [value_eq, value_eq, (under Φ).obj_tensor, Cells.tensorRight_tensor]

theorem commutes_ofHom_left (a : X.toGrayCat.hom i j) (l : ι) :
    (tensorLeft X a l).Commutes (ofHom Φ i l) (ofHom Φ j l) (tensorLeft Y ((under Φ).obj i j a) l)
      (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_fn_left (under Φ) a α
  iso x e := (congrArg (_ * ·) (actMap_refl Y _ _)).trans ((mul_one _).trans
    (value_passLeft Φ e a x))

theorem commutes_ofHom_right (i : ι) (b : X.toGrayCat.hom j l) :
    (tensorRight X i b).Commutes (ofHom Φ i l) (ofHom Φ i j)
      (tensorRight Y i ((under Φ).obj j l b)) (fun _ => Iso.refl _) where
  fn α := GrayCategories.cell_fn_right (under Φ) b α
  iso x e := by
    refine (congrArg (_ * ·) (actMap_refl Y _ _)).trans ((mul_one _).trans ?_)
    rw [cell_tensorRight_iso, cell_tensorRight_iso, map_one, one_mul, mul_one]
    exact value_tensorObj Φ x b e

end EquivariantFun

variable [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] {X D : CentralCat.{w, u} k ι E}
  {Y D' : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted t Y) (Ψ : D ⟶ restricted t D')

/-- The functor of relative tensor products given by two morphisms over `t`. -/
noncomputable def mapProduct :
    LinearGrayCat.Functor (relativeProduct X D) (relativeProduct Y D') where
  obj i j := onObj (EquivariantFun.ofHom Φ i j) (EquivariantFun.ofHom Ψ i j)
  fn i j := mapTwoFun (EquivariantFun.ofHom Φ i j) (EquivariantFun.ofHom Ψ i j)
  obj_unit i := Pair.ext' ((under Φ).obj_unit i) ((under Ψ).obj_unit i)
  obj_tensor _ _ := Pair.ext' ((under Φ).obj_tensor _ _) ((under Ψ).obj_tensor _ _)
  fn_left P _ _ := GrayCategories.heq_functor
    (Pair.ext' ((under Φ).obj_tensor _ _) ((under Ψ).obj_tensor _ _))
    (Pair.ext' ((under Φ).obj_tensor _ _) ((under Ψ).obj_tensor _ _)) fun α =>
      cell_map_map (EquivariantFun.commutes_ofHom_left Φ (Pair.fst P) _)
        (EquivariantFun.commutes_ofHom_left Ψ (Pair.snd P) _) α
  fn_right Q _ _ := GrayCategories.heq_functor
    (Pair.ext' ((under Φ).obj_tensor _ _) ((under Ψ).obj_tensor _ _))
    (Pair.ext' ((under Φ).obj_tensor _ _) ((under Ψ).obj_tensor _ _)) fun α =>
      cell_map_map (EquivariantFun.commutes_ofHom_right Φ _ (Pair.fst Q))
        (EquivariantFun.commutes_ofHom_right Ψ _ (Pair.snd Q)) α
  fn_interchange p q := (cell_eq_iff.1 ((congrArg GrayCategories.cell (map_ofPair _ _ _ _)).trans
    (cell_ofPair_congr
      (GrayCategories.cell_fn_interchange (under Φ) (PairHom.fst p) (PairHom.fst q))
      (GrayCategories.cell_fn_interchange (under Ψ) (PairHom.snd p) (PairHom.snd q))))).2.2.2.2

end FurtherProofs.RelativeProduct
