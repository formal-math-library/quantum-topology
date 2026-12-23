/-
Homomorphisms of free modules over a split algebra are linear 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Algebroids

/-!
# Homomorphisms of free modules over a split algebra

The homomorphisms of free modules over a split algebra are the linear 1-morphisms, and every
2-morphism between these is a map of modules.

## Main definitions

* `SplitAlgebra.Product.arrow p`: the 1-morphism of a homomorphism `p` of free modules.

## Main results

* `SplitAlgebra.Product.exists_component`: 2-morphisms are maps of modules.
* `SplitAlgebra.Product.isLinear_arrow`, `SplitAlgebra.Product.exists_moduleHom`: homomorphisms are
  linear 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra.Product

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell component mem_maps)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {S : SplitAlgebra D}
  (P : S.Product) {X Y : PUnit.{u + 1} × D.hom 0 0}

/-- The action on a free module is the multiplication. -/
theorem arr_action (X : PUnit.{u + 1} × D.hom 0 0) (a b : PUnit) :
    arr (P.algebroid.action X a b) = arr (P.mulAt X.2) :=
  (P.algebroid.arr_action X a b).trans (Eq.trans (congrArg (rightArr D X.2) (arr_castArr _ _ _))
    (P.arr_mulAt X.2).symm)

variable {P}

/-- The 1-morphism of a homomorphism of free modules. -/
def arrow (p : P.algebroid.ModuleHom X Y) : D.tensor S.obj X.2 ⟶ D.tensor S.obj Y.2 := p.app ⟨⟩

/-- The commutation of a homomorphism of free modules with the multiplications. -/
noncomputable def commute (p : P.algebroid.ModuleHom X Y) :
    P.mulAt X.2 ≫ arrow p ≅ ((D.left S.obj).map _ _).obj (arrow p) ≫ P.mulAt Y.2 :=
  castIso (p.nat ⟨⟩ ⟨⟩)
    ((arr_comp_eq _ _).trans ((congrArg (hcomp · (arr (arrow p))) (P.arr_action X _ _)).trans
      (arr_comp_eq _ _).symm))
    ((arr_comp_eq _ _).trans ((congrArg (hcomp (leftArr D S.obj (arr (arrow p))))
      (P.arr_action Y _ _)).trans (arr_comp_eq _ _).symm))

theorem cell_commute (p : P.algebroid.ModuleHom X Y) :
    Cells.cell (commute p).hom = Cells.cell (p.nat ⟨⟩ ⟨⟩).hom :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- **Homomorphisms of free modules are unital.** -/
theorem isUnital_commute (p : P.algebroid.ModuleHom X Y) :
    P.multiplication.IsUnital (arrow p) (Cells.cell (commute p).hom) := by
  have e₁ : arr (P.algebroid.mulHom ⟨⟩ ⟨⟩ ⟨⟩) = arr P.prod := arr_castArr _ _ _
  refine (P.isUnital_iff (commute p)).2 ?_
  rw [cell_commute]
  refine Eq.trans ?_ ((p.nat_mul ⟨⟩ ⟨⟩ ⟨⟩).trans ?_)
  · refine congrArg₂ (· * ·) (DFunLike.congr_fun (left_of_arr ?_) _)
      (congrArg₂ (· * ·) ?_ rfl)
    · exact (P.arr_mulAt _).trans (congrArg (rightArr D (D.tensor S.obj X.2)) e₁.symm)
    · exact (DFunLike.congr_fun (right_of_arr (P.arr_action Y _ _).symm) _).trans
        (congrArg _ (Algebroid.cross_of_arr_left e₁.symm _))
  · refine congrArg (_ * ·) (congrArg₂ (· * ·) (DFunLike.congr_fun (left_of_arr
      (congrArg (leftArr D S.obj) (P.arr_action X _ _))) _)
        (DFunLike.congr_fun (right_of_arr (P.arr_action Y _ _)) _))

/-- **2-morphisms between homomorphisms of free modules are maps of modules.** -/
theorem exists_component {p q : P.algebroid.ModuleHom X Y} (κ : arrow p ⟶ arrow q) :
    ∃ κ' : p ⟶ q, component κ' ⟨⟩ = κ := by
  have h : left (P.mulAt X.2) (Cells.cell κ) * Cells.cell (commute q).hom =
      Cells.cell (commute p).hom * right (P.mulAt Y.2) (tensorLeft D S.obj (Cells.cell κ)) :=
    Multiplication.IsUnital.natural (isUnital_commute p) ⟨_, rfl⟩ (isUnital_commute q) ⟨_, rfl⟩ κ
  refine ⟨⟨fun _ => κ, mem_maps fun _ _ => ?_⟩, rfl⟩
  rw [cell_commute, cell_commute] at h
  exact (congrArg (· * _) (DFunLike.congr_fun (left_of_arr (P.arr_action X _ _)) _)).trans
    (h.trans (congrArg (_ * ·) (DFunLike.congr_fun (right_of_arr (P.arr_action Y _ _).symm) _)))

/-- Homomorphisms of free modules are isomorphic if their 1-morphisms are. -/
theorem exists_iso {p q : P.algebroid.ModuleHom X Y} (e : arrow p ≅ arrow q) :
    ∃ e' : p ≅ q, component e'.hom ⟨⟩ = e.hom := by
  obtain ⟨κ, hκ⟩ := exists_component e.hom
  obtain ⟨κ', hκ'⟩ := exists_component e.inv
  exact ⟨⟨κ, κ', Algebroid.ModuleHom.maps_ext fun _ => congrArg Cells.cell
      ((congrArg₂ (· ≫ ·) hκ hκ').trans e.hom_inv_id), Algebroid.ModuleHom.maps_ext fun _ =>
        congrArg Cells.cell ((congrArg₂ (· ≫ ·) hκ' hκ).trans e.inv_hom_id)⟩, hκ⟩

/-- Homomorphisms of free modules are linear. -/
theorem isLinear_arrow (p : P.algebroid.ModuleHom X Y) : P.scalars.IsLinear (arrow p) :=
  Multiplication.Scalars.isLinear_of_commutes (commute p)

/-- The commutation of a 1-morphism with the actions. -/
noncomputable def natOf {g : D.tensor S.obj X.2 ⟶ D.tensor S.obj Y.2}
    (ν : P.mulAt X.2 ≫ g ≅ ((D.left S.obj).map _ _).obj g ≫ P.mulAt Y.2) (a b : PUnit) :
    P.algebroid.action X a b ≫ (g : P.algebroid.value X a ⟶ P.algebroid.value Y a) ≅
      ((D.left (P.algebroid.obj a b)).map (P.algebroid.value X b) (P.algebroid.value Y b)).obj g ≫
        P.algebroid.action Y a b :=
  castIso ν
    ((arr_comp_eq _ _).trans ((congrArg (hcomp · (arr g)) (P.arr_action X _ _).symm).trans
      (arr_comp_eq _ _).symm))
    ((arr_comp_eq _ _).trans ((congrArg (hcomp (leftArr D S.obj (arr g)))
      (P.arr_action Y _ _).symm).trans (arr_comp_eq _ _).symm))

/-- **Linear 1-morphisms are homomorphisms of free modules.** -/
theorem exists_moduleHom {g : D.tensor S.obj X.2 ⟶ D.tensor S.obj Y.2}
    (hg : P.scalars.IsLinear g) : ∃ p : P.algebroid.ModuleHom X Y, arrow p = g := by
  obtain ⟨ν, h⟩ := P.exists_commute hg
  have e₁ : arr (P.algebroid.mulHom ⟨⟩ ⟨⟩ ⟨⟩) = arr P.prod := arr_castArr _ _ _
  have e₂ : Cells.cell (natOf ν ⟨⟩ ⟨⟩).hom = Cells.cell ν.hom :=
    cell_of_cell (cell_castIso_hom _ _ _)
  refine ⟨⟨fun _ => g, fun a b => natOf ν a b, fun _ _ _ => ?_⟩, rfl⟩
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (· * ·) ((congrArg _ e₂).trans (DFunLike.congr_fun (left_of_arr ?_) _))
      (congrArg₂ (· * ·) ?_ rfl)
    · exact (congrArg (rightArr D (D.tensor S.obj X.2)) e₁).trans (P.arr_mulAt _).symm
    · exact (congrArg _ (Algebroid.cross_of_arr_left e₁ _)).trans
        (DFunLike.congr_fun (right_of_arr (P.arr_action Y _ _)) _)
  · refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
    · exact (congrArg _ e₂.symm).trans (DFunLike.congr_fun (left_of_arr
        (congrArg (leftArr D S.obj) (P.arr_action X _ _).symm)) _)
    · exact (congrArg (fun x => right _ (tensorLeft D S.obj x)) e₂.symm).trans
        (DFunLike.congr_fun (right_of_arr (P.arr_action Y _ _).symm) _)

end FurtherProofs.MultifusionClassification.SplitAlgebra.Product
