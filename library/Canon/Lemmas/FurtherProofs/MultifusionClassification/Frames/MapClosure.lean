/-
Operations on strict 2-functors and transformations that correspond under a map of families.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FamilyMaps

/-!
# Pairs that correspond under a map of 2-categories with an action

## Main results

* `ActedFamily.Map.FunOver.comp`: composites of 2-functors that correspond do so.
* `ActedFamily.Map.TransOver.comp`, `ActedFamily.Map.TransOver.under`,
  `ActedFamily.Map.TransOver.after`: the same for transformations.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open LinearTwoCat (heq_obj map_obj_heq)

namespace ActedFamily.Map

variable {k : Type w} [Field k] {ι κ : Type} {S S' : Type u} [Quiver.{u} S] [Quiver.{u} S']
  {M : ActedFamily.{w, u} k ι S} {M' : ActedFamily.{w, u} k κ S'} {f : κ → ι} {σ : S ⥤q S'}
  {F : Map M M' f σ} {i j l : κ}

/-- Identities correspond. -/
theorem funOver_id (i : κ) : F.FunOver (Fun.id M' i) (Fun.id M (f i)) :=
  ⟨fun _ => rfl, fun _ _ => HEq.rfl⟩

/-- Composites correspond. -/
theorem FunOver.comp {U' : M'.Fun i j} {U : M.Fun (f i) (f j)} {V' : M'.Fun j l}
    {V : M.Fun (f j) (f l)} (h : F.FunOver U' U) (h' : F.FunOver V' V) :
    F.FunOver (U'.comp V') (U.comp V) :=
  ⟨fun x => (congrArg U'.obj (h'.obj x)).trans (h.obj _), fun x y =>
    (U'.fn.heq_comp (h'.obj x) (h'.obj y) (h'.fn x y)).trans
      (comp_heq (V.fn.map x y) (h.obj _) (h.obj _) (h.fn _ _))⟩

/-- The values on images of 1-morphisms. -/
theorem FunOver.fn_obj {U' : M'.Fun i j} {U : M.Fun (f i) (f j)} (h : F.FunOver U' U)
    {x y : M.hom (f j)} (p : x ⟶ y) : (U'.fn.map _ _).obj (((F.fn j).map x y).obj p) ≍
      ((F.fn i).map _ _).obj ((U.fn.map x y).obj p) :=
  heq_obj (h.obj x) (h.obj y) (h.fn x y) p

/-- The values on images of words. -/
theorem FunOver.mapFun {U' : M'.Fun i j} {U : M.Fun (f i) (f j)} (h : F.FunOver U' U)
    (W : Cells (M.hom (f j))) :
    mapFun U'.fn (mapFun (F.fn j) W) = mapFun (F.fn i) (mapFun U.fn W) := by
  refine DFunLike.congr_fun (f := (Cells.mapFun U'.fn).comp (Cells.mapFun (F.fn j)))
    (g := (Cells.mapFun (F.fn i)).comp (Cells.mapFun U.fn)) (hom_ext fun {x y f g} η => ?_) W
  exact cell_of_cell (GrayCategories.cell_functor (h.obj x) (h.obj y) (h.fn x y) η)

/-- Identities correspond. -/
theorem transOver_id {U' : M'.Fun i j} {U : M.Fun (f i) (f j)} (h : F.FunOver U' U) :
    F.TransOver (Trans.id U') (Trans.id U) :=
  ⟨fun x => by
    refine HEq.trans ?_ (heq_of_eq ((F.fn i).map_id (U.obj x)).symm)
    exact h.obj x ▸ HEq.rfl, fun p => (Trans.cell_id_nat _).trans
      ((map_one _).symm.trans (congrArg _ (Trans.cell_id_nat p).symm))⟩

/-- Composites correspond. -/
theorem TransOver.comp {U' V' W' : M'.Fun i j} {U V W : M.Fun (f i) (f j)} (hU : F.FunOver U' U)
    (hV : F.FunOver V' V) (hW : F.FunOver W' W) {T' : Trans U' V'} {T : Trans U V}
    {T₁' : Trans V' W'} {T₁ : Trans V W} (h : F.TransOver T' T) (h' : F.TransOver T₁' T₁) :
    F.TransOver (T'.comp T₁') (T.comp T₁) :=
  ⟨fun x => (LinearTwoCat.heq_comp (hU.obj x) (hV.obj x) (hW.obj x) (h.app x) (h'.app x)).trans
    (heq_of_eq ((F.fn i).map_comp _ _).symm), fun {x y} p => by
      refine (T'.cell_compNat T₁' _).trans (Eq.trans ?_
        (congrArg (Cells.mapFun (F.fn i)) (T.cell_compNat T₁ p)).symm)
      rw [map_mul, mapFun_left, mapFun_right, h'.nat, h.nat]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun (left_heq (hU.obj x) (hV.obj x) (h.app x)) _)
        (DFunLike.congr_fun (right_heq (hV.obj y) (hW.obj y) (h'.app y)) _)⟩

/-- Images under 2-functors correspond. -/
theorem TransOver.under {U' : M'.Fun i j} {U : M.Fun (f i) (f j)} (hU : F.FunOver U' U)
    {V' W' : M'.Fun j l} {V W : M.Fun (f j) (f l)} (hV : F.FunOver V' V) (hW : F.FunOver W' W)
    {T' : Trans V' W'} {T : Trans V W} (h : F.TransOver T' T) :
    F.TransOver (Trans.under U' T') (Trans.under U T) :=
  ⟨fun x => (map_obj_heq U'.fn (hV.obj x) (hW.obj x) (h.app x)).trans (hU.fn_obj _), fun p => by
    refine (Trans.cell_underNat U' T' _).trans (Eq.trans ?_
      (congrArg (Cells.mapFun (F.fn i)) (Trans.cell_underNat U T p)).symm)
    rw [h.nat, hU.mapFun]⟩

/-- Restrictions along 2-functors correspond. -/
theorem TransOver.after {U' V' : M'.Fun i j} {U V : M.Fun (f i) (f j)}
    {T' : Trans U' V'} {T : Trans U V} (h : F.TransOver T' T) {W' : M'.Fun j l}
    {W : M.Fun (f j) (f l)} (hW : F.FunOver W' W) :
    F.TransOver (T'.after W') (T.after W) :=
  ⟨fun x => (T'.app_heq (hW.obj x)).trans (h.app _), fun {x y} p =>
    (T'.cell_nat_heq (hW.obj x) (hW.obj y) (hW.fn_obj p)).trans (h.nat _)⟩

end ActedFamily.Map

end FurtherProofs.MultifusionClassification
