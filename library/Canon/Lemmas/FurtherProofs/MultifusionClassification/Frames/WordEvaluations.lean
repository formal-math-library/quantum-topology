/-
Evaluations of free left modules as a transformation of words.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Evaluations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords

/-!
# The evaluations as a transformation

The evaluations of free left modules at an element form a transformation that commutes with the
action on the right, from the free left modules on the values there to the identity.

## Main definitions

* `Algebroid.evalTrans hA g hr`: this transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {G : Type u} {A : Algebroid D G} (hA : A.IsCoherent) (g : G) {r : D.hom 0 0}
  (hr : r = D.unit 0)

variable {hA} in
/-- Maps with equal values have the same element, if their ends are equal with theirs. -/
theorem cell_congr_of_arr {X Y X' Y' : modules hA} {p q : X ⟶ Y} {p' q' : X' ⟶ Y'}
    (hp : arr p = arr p') (hq : arr q = arr q') {κ : p ⟶ q} {κ' : p' ⟶ q'}
    (h : ∀ g, Cells.cell (component κ g) = Cells.cell (component κ' g)) :
    Cells.cell κ = Cells.cell κ' := by
  cases hp
  obtain rfl := eq_of_arr hq
  exact congrArg Cells.cell (maps_ext h)

/-- The evaluation at `g`, from the free left module on a multiple of the value by the unit. -/
noncomputable def evalApp (X : modules hA) : wordObj hA hA g r g X ⟶ X :=
  castArr (B := modules hA) (evaluation hA X g)
    (congrArg (Prod.mk g) ((D.unit_tensor _).symm.trans (congrArg (D.tensor · _) hr.symm))) rfl

/-- The evaluation with its ends. -/
theorem arr_evalApp (X : modules hA) :
    arr (evalApp hA g hr X) = arr (B := modules hA) (evaluation hA X g) := arr_castArr _ _ _

/-- The value of the evaluation, with its ends. -/
theorem arr_app_evalApp (X : modules hA) (h : G) :
    arr (ModuleHom.app (evalApp hA g hr X) h) = arr (A.action X h g) :=
  congrArg (mapArr (valueFun hA h)) (arr_evalApp hA g hr X)

include hr in
/-- Free left modules on multiples by the unit. -/
theorem arr_wordFun {X Y : modules hA} (p : X ⟶ Y) :
    arr (((wordFun hA hA g r g).map X Y).obj p) =
      arr (B := modules hA) (A.freeHom g (ModuleHom.app p g)) := by
  have e : leftArr D r (arr (ModuleHom.app p g)) = arr (ModuleHom.app p g) := by
    rw [hr, leftArr_unit]
  exact congrArg (mapArr (freeFun g hA)) e

/-- The evaluations are natural. -/
noncomputable def evalAppNat {X Y : modules hA} (p : X ⟶ Y) :
    evalApp hA g hr X ≫ p ≅ ((wordFun hA hA g r g).map X Y).obj p ≫ evalApp hA g hr Y :=
  castIso (B := modules hA) (evalSwap hA p g) (arr_comp (arr_evalApp hA g hr X).symm rfl)
    (arr_comp (arr_wordFun hA g hr p).symm (arr_evalApp hA g hr Y).symm)

/-- The naturality of the evaluations, in words. -/
theorem mapFun_evalAppNat {X Y : modules hA} (p : X ⟶ Y) (h : G) :
    mapFun (valueFun hA h) (Cells.cell (evalAppNat hA g hr p).hom) =
      Cells.cell (ModuleHom.nat p h g).hom :=
  congrArg (mapFun (valueFun hA h)) (cell_of_cell (cell_castIso_hom _ _ _))

/-- The naturality of the evaluations respects 2-morphisms. -/
theorem evalAppNat_natural {X Y : modules hA} {p q : X ⟶ Y} (θ : p ⟶ q) :
    evalApp hA g hr X ◁ θ ≫ (evalAppNat hA g hr q).hom =
      (evalAppNat hA g hr p).hom ≫ ((wordFun hA hA g r g).map X Y).map θ ▷ evalApp hA g hr Y := by
  refine ext_valueFun hA fun h => ?_
  rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, map_mul,
    Cells.mapFun_left, Cells.mapFun_right, mapFun_evalAppNat, mapFun_evalAppNat]
  refine (congrArg (· * _) ?_).trans ((cell_maps θ h g).trans (congrArg (_ * ·) ?_))
  · exact DFunLike.congr_fun (left_of_arr (arr_app_evalApp hA g hr X h)) _
  · have e : Cells.cell (component θ g) = tensorLeft D r (Cells.cell (component θ g)) := by
      rw [hr, Cells.tensorLeft_unit]
    exact (DFunLike.congr_fun (right_of_arr (arr_app_evalApp hA g hr Y h).symm) _).trans
      (congrArg (right _) (congrArg (tensorLeft D (A.obj h g)) e))

/-- The naturality of the evaluations at an identity. -/
theorem cell_evalAppNat_id (X : modules hA) :
    Cells.cell (evalAppNat hA g hr (𝟙 X)).hom = 1 := by
  have h : evalApp hA g hr X ≫ 𝟙 X =
      ((wordFun hA hA g r g).map X X).obj (𝟙 X) ≫ evalApp hA g hr X := by
    rw [(wordFun hA hA g r g).map_id, Strict.id_comp, Strict.comp_id]
  rw [← Cells.cell_eqToHom h]
  refine congrArg _ (ext_valueFun hA fun g' => ?_)
  rw [Cells.cell_eqToHom, map_one, mapFun_evalAppNat]
  exact cell_id_nat g' g

/-- The naturality of the evaluations at a composite. -/
theorem cell_evalAppNat_comp {X Y Z : modules hA} (p : X ⟶ Y) (q : Y ⟶ Z) :
    Cells.cell (evalAppNat hA g hr (p ≫ q)).hom =
      right q (Cells.cell (evalAppNat hA g hr p).hom) *
        left (((wordFun hA hA g r g).map X Y).obj p) (Cells.cell (evalAppNat hA g hr q).hom) := by
  have e : Cells.cell (eqToHom (Strict.assoc _ _ _).symm ≫ (evalAppNat hA g hr p).hom ▷ q ≫
      eqToHom (Strict.assoc _ _ _) ≫ ((wordFun hA hA g r g).map X Y).obj p ◁
        (evalAppNat hA g hr q).hom ≫ eqToHom ((Strict.assoc _ _ _).symm.trans
          (congrArg (· ≫ evalApp hA g hr Z) ((wordFun hA hA g r g).map_comp p q).symm))) =
      right q (Cells.cell (evalAppNat hA g hr p).hom) *
        left (((wordFun hA hA g r g).map X Y).obj p) (Cells.cell (evalAppNat hA g hr q).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell]
  rw [← e]
  refine congrArg _ (ext_valueFun hA fun g' => ?_)
  rw [e, map_mul, Cells.mapFun_left, Cells.mapFun_right, mapFun_evalAppNat]
  refine (ModuleHom.cell_compNat p q g' g).trans (congrArg₂ (· * ·)
    (congrArg (right _) (mapFun_evalAppNat hA g hr p g').symm) ?_)
  exact (DFunLike.congr_fun (left_of_arr (congrArg (mapArr (valueFun hA g'))
    (arr_wordFun hA g hr p)).symm) _).trans
      (congrArg (left _) (mapFun_evalAppNat hA g hr q g').symm)

variable (s : D.hom 0 0)

/-- The evaluations commute with products on the right, with their ends. -/
theorem arr_evalApp_act (X : modules hA) : arr (evalApp hA g hr (actObj hA s X)) =
    arr (((actFun hA s).map _ _).obj (evalApp hA g hr X)) := by
  have e : (g, A.value (actObj hA s X) g) = actObj hA s (g, A.value X g) :=
    congrArg (Prod.mk g) (D.tensor_assoc _ _ _).symm
  refine (arr_evalApp hA g hr _).trans ((arr_eq_of_heq (B := modules hA) e rfl (heq_of_arr e rfl
    (fun h => ?_) fun h j => ?_)).trans (congrArg (mapArr (actFun hA s))
      (arr_evalApp hA g hr X).symm))
  · exact (arr_action_tensor s h g).trans (arr_actApp s (evaluation hA X g) h).symm
  · exact (cell_evaluation_nat hA (actObj hA s X) g h j).trans ((associator_tensor s h j g).trans
      ((congrArg (tensorRight D s) (cell_evaluation_nat hA X g h j).symm).trans
        (cell_actNat s (evaluation hA X g) h j).symm))

/-- The naturality of the evaluations commutes with products on the right. -/
theorem cell_evalAppNat_act {X Y : modules hA} (p : X ⟶ Y) :
    Cells.cell (evalAppNat hA g hr (((actFun hA s).map X Y).obj p)).hom =
      mapFun (actFun hA s) (Cells.cell (evalAppNat hA g hr p).hom) := by
  refine cell_congr_of_arr (κ' := ((actFun hA s).map _ _).map (evalAppNat hA g hr p).hom) ?_ ?_
    fun h => ?_
  · exact (arr_comp (arr_evalApp_act hA g hr s X) rfl).trans
      (congrArg arr ((actFun hA s).map_comp _ _).symm)
  · refine (arr_comp ?_ (arr_evalApp_act hA g hr s Y)).trans
      (congrArg arr ((actFun hA s).map_comp _ _).symm)
    exact arr_eq_of_heq (wordFun_actObj hA hA g r g s X) (wordFun_actObj hA hA g r g s Y)
      (LinearTwoCat.heq_obj (wordFun_actObj hA hA g r g s X) (wordFun_actObj hA hA g r g s Y)
        (wordFun_act hA hA g r g s X Y) p)
  · exact (mapFun_evalAppNat hA g hr (act s p) h).trans ((cell_actNat s p h g).trans
      ((congrArg (tensorRight D s) (mapFun_evalAppNat hA g hr p h).symm).trans
        (cell_actMap s (evalAppNat hA g hr p).hom h).symm))

/-- The naturality of the evaluations at products with 1-morphisms on the right. -/
theorem cell_evalAppNat_edge {s t : D.hom 0 0} (φ : s ⟶ t) (X : modules hA) :
    Cells.cell (evalAppNat hA g hr (actEdge hA φ X)).hom =
      Cells.cell (actSwap hA φ (evalApp hA g hr X)).hom := by
  refine cell_congr_of_arr (arr_comp (arr_evalApp_act hA g hr s X) rfl) (arr_comp (arr_eq_of_heq
    (wordFun_actObj hA hA g r g s X) (wordFun_actObj hA hA g r g t X)
      (wordFun_edge hA hA g r g φ X)) (arr_evalApp_act hA g hr t X)) fun h => ?_
  exact (mapFun_evalAppNat hA g hr _ h).trans ((cell_actEdge hA φ X h g).trans
    ((cross_of_arr_left (arr_app_evalApp hA g hr X h).symm φ).trans
      (cell_actSwap hA φ (evalApp hA g hr X) h).symm))

end

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  {i : ι}

/-- The evaluations at `g`, as a transformation. -/
noncomputable def evalTrans (g : G i) {r : D.hom 0 0} (hr : r = D.unit 0) :
    ActedFamily.Trans (word hA g r g) (ActedFamily.Fun.id _ i) where
  app := evalApp (hA i) g hr
  nat := evalAppNat (hA i) g hr
  natural := evalAppNat_natural (hA i) g hr
  nat_id := cell_evalAppNat_id (hA i) g hr
  nat_comp := cell_evalAppNat_comp (hA i) g hr
  app_act s X := (Quiver.Total.mk.inj (arr_evalApp_act (hA i) g hr s X)).2.2
  nat_act s _ _ := cell_evalAppNat_act (hA i) g hr s
  nat_edge := cell_evalAppNat_edge (hA i) g hr

end Algebroid

end FurtherProofs.MultifusionClassification
