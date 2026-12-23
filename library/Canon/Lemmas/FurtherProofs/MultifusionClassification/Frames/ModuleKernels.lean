/-
Transformations of strict 2-functors of free left modules from their values at modules of rank one.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.EdgeLaws
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Extensions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeSections

/-!
# Transformations from values at free left modules of rank one

Let `U` and `V` be words of free left modules.  A family of 1-morphisms between their values at free
left modules of rank one extends to a transformation that commutes with the action on the right, if
it is natural for the evaluations, and these naturalities are compatible with each other.

## Main definitions

* `Algebroid.multiple b X`: the products of the 1-morphisms `b` with objects on the right.
* `Algebroid.IsAssociative b ρ`: the naturalities `ρ` for the evaluations are compatible.

## Main results

* `Algebroid.exists_trans`: the extension.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right mapFun tensorLeft tensorRight)

/-- The value of a strict 2-functor at a 1-morphism. -/
abbrev ActedFamily.Fun.arrow {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
    {M : ActedFamily.{w, u} k ι S} {i j : ι} (U : M.Fun i j) {x y : M.hom j} (p : x ⟶ y) :
    U.obj x ⟶ U.obj y :=
  (U.fn.map x y).obj p

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}
  {U V : (moduleFamily hA).Fun i j}

/-- The value of a strict 2-functor at a free left module, from its value at one of rank one. -/
theorem act_obj_unit (U : (moduleFamily hA).Fun i j) (X : (moduleFamily hA).hom j) :
    (moduleFamily hA).act X.2 (U.obj (X.1, D.unit 0)) = U.obj X :=
  (U.obj_act X.2 (X.1, D.unit 0)).symm.trans
    (congrArg (fun s => U.obj (X.1, s)) (D.unit_tensor X.2))

variable (b : ∀ l : G j, U.obj (l, D.unit 0) ⟶ V.obj (l, D.unit 0))

/-- The products of some 1-morphisms with objects on the right. -/
def multiple (X : (moduleFamily hA).hom j) : U.obj X ⟶ V.obj X :=
  castArr ((((moduleFamily hA).fn X.2).map _ _).obj (b X.1)) (act_obj_unit U X) (act_obj_unit V X)

/-- Products with objects on the right, with their ends. -/
theorem arr_multiple (X : (moduleFamily hA).hom j) :
    arr (multiple b X) = arr ((((moduleFamily hA).fn X.2).map _ _).obj (b X.1)) :=
  arr_castArr _ _ _

/-- Products with objects on the right, for a product with the unit. -/
theorem arr_multiple_unit (m : G j) (r : D.hom 0 0) :
    arr (multiple b (m, D.tensor (D.unit 0) r)) =
      arr ((((moduleFamily hA).fn r).map _ _).obj (b m)) :=
  (arr_multiple b (m, D.tensor (D.unit 0) r)).trans
    (congrArg (fun s => arr ((((moduleFamily hA).fn s).map _ _).obj (b m))) (D.unit_tensor r))

/-- Products with two objects on the right, with their ends. -/
theorem arr_act_multiple (s : D.hom 0 0) (X : (moduleFamily hA).hom j) :
    arr ((((moduleFamily hA).fn s).map _ _).obj (multiple b X)) =
      arr (multiple b ((moduleFamily hA).act s X)) :=
  (congrArg (mapArr ((moduleFamily hA).fn s)) (arr_multiple b X)).trans
    ((arr_act_tensor (hA i) X.2 s (b X.1)).symm.trans
      (arr_multiple b ((moduleFamily hA).act s X)).symm)

/-- The action of a 1-morphism commutes with strict 2-functors, with its ends. -/
theorem arr_fn_edge (U : (moduleFamily hA).Fun i j) {r s : D.hom 0 0} (φ : r ⟶ s)
    (X : (moduleFamily hA).hom j) : arr (U.arrow ((moduleFamily hA).edge φ X)) =
      arr ((moduleFamily hA).edge φ (U.obj X)) :=
  arr_eq_of_heq (U.obj_act r X) (U.obj_act s X) (U.fn_edge φ X)

/-- The evaluations of multiples, with their ends. -/
theorem arr_evalTrans (m : G j) (X : (moduleFamily hA).hom j) :
    arr ((evalTrans hA m rfl).app X) = arr ((((moduleFamily hA).fn X.2).map _ _).obj
      ((evalTrans hA m rfl).app (X.1, D.unit 0))) := by
  refine Eq.trans ?_ (arr_evalApp_act (hA j) m rfl X.2 (X.1, D.unit 0))
  exact congrArg (fun s => arr ((evalTrans hA m rfl).app (X.1, s))) (D.unit_tensor X.2).symm

/-- The images of the evaluations of multiples, with their ends. -/
theorem arr_map_evalTrans (U : (moduleFamily hA).Fun i j) (m : G j) (X : (moduleFamily hA).hom j) :
    arr (U.arrow ((evalTrans hA m rfl).app X)) = arr ((((moduleFamily hA).fn X.2).map _ _).obj
      (U.arrow (evaluation (hA j) (X.1, D.unit 0) m))) := by
  refine (congrArg (mapArr U.fn) (arr_evalTrans m X)).trans ((arr_eq_of_heq (U.obj_act _ _)
    (U.obj_act _ _) (U.fn_act_obj X.2 ((evalTrans hA m rfl).app (X.1, D.unit 0)))).trans ?_)
  exact congrArg (fun p => mapArr ((moduleFamily hA).fn X.2) (mapArr U.fn p))
    (arr_evalApp (hA j) m rfl (X.1, D.unit 0))

/-- The products at the values of a multiple. -/
theorem arr_multiple_value (m : G j) (X : (moduleFamily hA).hom j) :
    arr (multiple b ((word hA m (D.unit 0) m).obj X)) =
      arr ((((moduleFamily hA).fn X.2).map _ _).obj
        (multiple b (m, (A j).value (X.1, D.unit 0) m))) := by
  refine (arr_multiple_unit b m _).trans (Eq.trans ?_ ((arr_act_multiple b X.2 _).trans
    (arr_multiple b ((moduleFamily hA).act X.2 (m, (A j).value (X.1, D.unit 0) m)))).symm)
  refine congrArg (fun s => arr ((((moduleFamily hA).fn s).map _ _).obj (b m))) ?_
  exact (congrArg (D.tensor ((A j).obj m X.1)) (D.unit_tensor X.2).symm).trans
    (D.tensor_assoc _ _ _).symm

variable (hU : IsWord hA U) (hV : IsWord hA V)
  (ρ : ∀ l m : G j, multiple b (m, (A j).value (l, D.unit 0) m) ≫
      V.arrow (evaluation (hA j) (l, D.unit 0) m) ≅
    U.arrow (evaluation (hA j) (l, D.unit 0) m) ≫ b l)

/-- The kernel of a family of 1-morphisms that is natural for the evaluations. -/
noncomputable def kernel : Kernel (ActedFamily.covers (fun m : G j => word hA m (D.unit 0) m)
    fun m => evalTrans hA m rfl) U.fn V.fn where
  app := multiple b
  nat m {X Y} p := castIso ((moduleFamily hA).swap (ModuleHom.app p m) (b m))
    (arr_comp (arr_multiple_unit b m _).symm (arr_fn_edge V _ (m, D.unit 0)).symm)
    (arr_comp (arr_fn_edge U _ (m, D.unit 0)).symm (arr_multiple_unit b m _).symm)
  eval m X := castIso ((((moduleFamily hA).fn X.2).map _ _).mapIso (ρ X.1 m))
    ((congrArg arr (((moduleFamily hA).fn X.2).map_comp _ _)).trans
      (arr_comp (arr_multiple_value b m X).symm (arr_map_evalTrans V m X).symm))
    ((congrArg arr (((moduleFamily hA).fn X.2).map_comp _ _)).trans
      (arr_comp (arr_map_evalTrans U m X).symm (arr_multiple b X).symm))
  natural m X Y p q θ := by
    have e (r : D.hom 0 0) : left (multiple b (m, D.tensor (D.unit 0) r)) =
      left ((((moduleFamily hA).fn r).map _ _).obj (b m)) := left_of_arr (arr_multiple_unit b m r)
    have e' (r : D.hom 0 0) : right (multiple b (m, D.tensor (D.unit 0) r)) =
      right ((((moduleFamily hA).fn r).map _ _).obj (b m)) := right_of_arr (arr_multiple_unit b m r)
    refine (congrArg₂ (· * ·) ?_ (cell_of_cell (cell_castIso_hom _ _ _))).trans
      ((cell_actSwap_natural (hA i) (component θ m) (b m)).trans
        (congrArg₂ (· * ·) (cell_of_cell (cell_castIso_hom _ _ _)) ?_).symm)
    · exact (congrArg _ (hV.cell_actCell (component θ m) (m, D.unit 0))).trans
        (DFunLike.congr_fun (e _) _)
    · exact (congrArg _ (hU.cell_actCell (component θ m) (m, D.unit 0))).trans
        (DFunLike.congr_fun (e' _) _)
  nat_comp m X Y Z p q := by
    refine (cell_of_cell (cell_castIso_hom _ _ _)).trans ((cell_actSwap_comp_edge (hA i)
      (ModuleHom.app p m) (ModuleHom.app q m) (b m)).trans (congrArg₂ (· * ·) ?_ ?_))
    · exact (DFunLike.congr_fun (right_of_arr (arr_fn_edge V _ (m, D.unit 0)).symm) _).trans
        (congrArg _ (cell_of_cell (cell_castIso_hom _ _ _)).symm)
    · exact (DFunLike.congr_fun (left_of_arr (arr_fn_edge U _ (m, D.unit 0)).symm) _).trans
        (congrArg _ (cell_of_cell (cell_castIso_hom _ _ _)).symm)

/-- The naturality of the kernel on the covers, in words. -/
theorem cell_kernel_nat (m : G j) {X Y : (moduleFamily hA).hom j} (p : X ⟶ Y) :
    Cells.cell ((kernel b hU hV ρ).nat m p).hom =
      Cells.cell ((moduleFamily hA).swap (ModuleHom.app p m) (b m)).hom :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The naturality of the kernel for the maps from the covers, in words. -/
theorem cell_kernel_eval (m : G j) (X : (moduleFamily hA).hom j) :
    Cells.cell ((kernel b hU hV ρ).eval m X).hom =
      mapFun ((moduleFamily hA).fn X.2) (Cells.cell (ρ X.1 m).hom) :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The kernel commutes with the action. -/
theorem isActed_kernel : ActedFamily.IsActed (kernel b hU hV ρ) where
  app_act r X := (Quiver.Total.mk.inj (arr_act_multiple b r X)).2.2.symm
  nat_act r m X Y p := by
    refine (cell_kernel_nat b hU hV ρ m _).trans (Eq.trans ?_
      (congrArg _ (cell_kernel_nat b hU hV ρ m p)).symm)
    exact (cell_actSwap_congr (hA i) (arr_actApp r p m) rfl).trans
      (cell_actSwap_right (hA i) (ModuleHom.app p m) r (b m))
  eval_act r m X := by
    refine (cell_kernel_eval b hU hV ρ m _).trans (Eq.trans ?_
      (congrArg _ (cell_kernel_eval b hU hV ρ m X)).symm)
    exact actFun_tensor (hA i) X.2 r _

/-- Free left modules of 1-morphisms, with their ends. -/
theorem arr_freeHom_unit (U : (moduleFamily hA).Fun i j) (l : G j) {s t : D.hom 0 0} (φ : s ⟶ t) :
    arr (U.arrow ((A j).freeHom l φ)) = arr ((moduleFamily hA).edge φ (U.obj (l, D.unit 0))) := by
  refine Eq.trans ?_ (arr_fn_edge U φ (l, D.unit 0))
  exact congrArg (fun p => mapArr U.fn (mapArr (freeFun l (hA j)) p)) (leftArr_unit D (arr φ)).symm

/-- The naturality of a kernel at free left modules of 1-morphisms. -/
def freeSwap (l : G j) {s t : D.hom 0 0} (φ : s ⟶ t) :
    multiple b (l, s) ≫ V.arrow ((A j).freeHom l φ) ≅
      U.arrow ((A j).freeHom l φ) ≫ multiple b (l, t) :=
  castIso ((moduleFamily hA).swap φ (b l))
    (arr_comp (arr_multiple b (l, s)).symm (arr_freeHom_unit V l φ).symm)
    (arr_comp (arr_freeHom_unit U l φ).symm (arr_multiple b (l, t)).symm)

/-- The naturality of a kernel at free left modules of 1-morphisms, in words. -/
theorem cell_freeSwap (l : G j) {s t : D.hom 0 0} (φ : s ⟶ t) :
    Cells.cell (freeSwap b l φ).hom = Cells.cell ((moduleFamily hA).swap φ (b l)).hom :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The naturality of the evaluations at free left modules of 1-morphisms. -/
theorem cell_nat_freeHom (U : (moduleFamily hA).Fun i j) (l m : G j) {s t : D.hom 0 0} (φ : s ⟶ t) :
    mapFun U.fn (Cells.cell ((evalTrans hA m rfl).nat ((A j).freeHom l φ)).hom) =
      Cells.cell ((moduleFamily hA).swap φ
        (U.arrow (evaluation (hA j) (l, D.unit 0) m))).hom := by
  have e (r : D.hom 0 0) : ((l, r) : (moduleFamily hA).hom j) = (l, D.tensor (D.unit 0) r) :=
    congrArg (Prod.mk l) (D.unit_tensor r).symm
  have h : (A j).freeHom l φ ≍ (moduleFamily hA).edge φ (l, D.unit 0) :=
    (Quiver.Total.mk.inj (congrArg (mapArr (freeFun l (hA j))) (leftArr_unit D (arr φ)))).2.2.symm
  refine (congrArg (mapFun U.fn) (((evalTrans hA m rfl).cell_nat_heq (e s) (e t) h).trans
    ((evalTrans hA m rfl).nat_edge φ (l, D.unit 0)))).trans ((U.fn_swap φ _).trans ?_)
  exact cell_actSwap_congr (hA i) rfl (congrArg (mapArr U.fn)
    (arr_evalApp (hA j) m rfl (l, D.unit 0)))

/-- Kernels are natural at free left modules of 1-morphisms. -/
theorem isNatural_freeSwap (l : G j) {s t : D.hom 0 0} (φ : s ⟶ t) :
    (kernel b hU hV ρ).IsNatural ((A j).freeHom l φ) (freeSwap b l φ) := by
  intro m
  have e := cell_actSwap_map (hA i) φ (ρ l m).hom
  have e₁ := (moduleFamily hA).swap_comp φ (U.arrow (evaluation (hA j) (l, D.unit 0) m)) (b l)
  have e₂ := (moduleFamily hA).swap_comp φ (multiple b (m, (A j).value (l, D.unit 0) m))
    (V.arrow (evaluation (hA j) (l, D.unit 0) m))
  refine (mul_assoc _ _ _).trans ((congrArg₂ (· * ·) ?_ ((congrArg₂ (· * ·) ?_ ?_).trans
    e₁.symm)).trans (e.trans (congrArg₂ (· * ·) (e₂.trans (congrArg₂ (· * ·) ?_ ?_)) ?_)))
  · exact (congrArg _ (cell_kernel_eval b hU hV ρ m (l, s))).trans
      (DFunLike.congr_fun (right_of_arr (arr_freeHom_unit V l φ)) _)
  · exact (congrArg _ (cell_freeSwap b l φ)).trans
      (DFunLike.congr_fun (left_of_arr (arr_map_evalTrans U m (l, s))) _)
  · exact (congrArg _ (cell_nat_freeHom U l m φ)).trans
      (DFunLike.congr_fun (right_of_arr (arr_multiple b (l, t))) _)
  · exact ((congrArg _ (cell_nat_freeHom V l m φ)).trans
      (DFunLike.congr_fun (left_of_arr (arr_multiple_value b m (l, s))) _)).symm
  · refine (DFunLike.congr_fun (right_of_arr (arr_map_evalTrans V m (l, t)).symm) _).trans
      (congrArg _ (Eq.trans ?_ (cell_kernel_nat b hU hV ρ m _).symm))
    refine (cell_actSwap_congr (hA i) rfl (arr_multiple b (m, (A j).value (l, D.unit 0) m))).trans
      ((cell_actSwap_left (hA i) φ _ (b m)).symm.trans (cell_actSwap_congr (hA i) ?_ rfl))
    exact congrArg (leftArr D · (arr φ)) (D.tensor_unit _)
  · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans
      (congrArg _ (cell_kernel_eval b hU hV ρ m (l, t)).symm)
    refine (arr_fn_edge U φ (m, (A j).value (l, D.unit 0) m)).symm.trans ?_
    have h : leftArr D ((A j).value (l, D.unit 0) m) (arr φ) =
        leftArr D (D.unit 0) (leftArr D ((A j).obj m l) (arr φ)) :=
      (congrArg (leftArr D · (arr φ)) (D.tensor_unit _)).trans (leftArr_unit D _).symm
    exact congrArg (fun p => mapArr U.fn (mapArr (freeFun m (hA j)) p)) h

/-- A family of 2-morphisms between values at free left modules of rank one is compatible with the
evaluations. -/
def IsAssociative : Prop := ∀ (l m n : G j) (g : G i),
  right (ModuleHom.app (V.arrow (evaluation (hA j) (l, D.unit 0) m)) g)
        (tensorRight D ((A j).value (l, D.unit 0) m) (Cells.cell (component (ρ m n).hom g))) *
      left (ModuleHom.app (U.arrow (evaluation (hA j) (m, (A j).value (l, D.unit 0) m) n)) g)
        (Cells.cell (component (ρ l m).hom g)) *
      right (ModuleHom.app (b l) g) (mapFun (valueFun (hA i) g) (mapFun U.fn (Cells.cell
        (evalSwap (hA j) (evaluation (hA j) (l, D.unit 0) m) n).hom))) =
    left (ModuleHom.app (multiple b (n, (A j).value (m, (A j).value (l, D.unit 0) m) n)) g)
        (mapFun (valueFun (hA i) g) (mapFun V.fn (Cells.cell
          (evalSwap (hA j) (evaluation (hA j) (l, D.unit 0) m) n).hom))) *
      right (ModuleHom.app (V.arrow (evaluation (hA j) (l, D.unit 0) n)) g)
        (Cells.cross D (ModuleHom.app (b n) g) ((A j).action (l, D.unit 0) n m)) *
      left (ModuleHom.app (U.arrow ((A j).freeHom n ((A j).action (l, D.unit 0) n m))) g)
        (Cells.cell (component (ρ l n).hom g))

/-- Products with the unit on the right, with their ends. -/
theorem arr_multiple_one (l : G j) : arr (multiple b (l, D.unit 0)) = arr (b l) :=
  (arr_multiple b (l, D.unit 0)).trans (arr_act_unit (hA i) (b l))

/-- The evaluations of free left modules of rank one, with their ends. -/
theorem arr_arrow_evaluation (U : (moduleFamily hA).Fun i j) (l m : G j) :
    arr (U.arrow ((evalTrans hA m rfl).app (l, D.unit 0))) =
      arr (U.arrow (evaluation (hA j) (l, D.unit 0) m)) :=
  congrArg (mapArr U.fn) (arr_evalApp (hA j) m rfl (l, D.unit 0))

/-- The naturality of the evaluations at the evaluations of free left modules of rank one. -/
theorem cell_nat_evaluation (l m n : G j) :
    Cells.cell ((evalTrans hA n rfl).nat ((evalTrans hA m rfl).app (l, D.unit 0))).hom =
      Cells.cell (B := modules (hA j))
        (evalSwap (hA j) (evaluation (hA j) (l, D.unit 0) m) n).hom := by
  refine ((evalTrans hA n rfl).cell_nat_heq (congrArg (Prod.mk m) (D.unit_tensor _)) rfl
    (p' := evaluation (hA j) (l, D.unit 0) m)
    (Quiver.Total.mk.inj (arr_evalApp (hA j) m rfl (l, D.unit 0))).2.2).trans ?_
  exact cell_of_cell (cell_castIso_hom _ _ _)

/-- Kernels are natural at the evaluations of free left modules of rank one. -/
theorem isNatural_evaluation (h : IsAssociative b ρ) (l m : G j) :
    (kernel b hU hV ρ).IsNatural ((evalTrans hA m rfl).app (l, D.unit 0))
      ((kernel b hU hV ρ).eval m (l, D.unit 0)) := by
  refine Kernel.isNatural_of_forall (valueFun (hA i)) (ext_valueFun (hA i)) fun n g => ?_
  have e := h l m n g
  refine (map_mul _ _ _).trans (Eq.trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) ?_ ?_)) ?_) (e.trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)) ?_)).symm))
  · refine (Cells.mapFun_right _ _ _).trans ((DFunLike.congr_fun (right_of_arr
      (congrArg (mapArr (valueFun (hA i) g)) (arr_arrow_evaluation V l m))) _).trans
        (congrArg _ ?_))
    refine (congrArg (mapFun (valueFun (hA i) g)) (cell_kernel_eval b hU hV ρ n
      (m, D.tensor (D.unit 0) ((A j).value (l, D.unit 0) m)))).trans
        ((cell_actMap _ (ρ m n).hom g).trans ?_)
    exact congrArg (fun s => tensorRight D s _) (D.unit_tensor _)
  · refine (Cells.mapFun_left _ _ _).trans ((DFunLike.congr_fun (left_of_arr ?_) _).trans
      (congrArg _ ?_))
    · exact congrArg (fun p => mapArr (valueFun (hA i) g) (mapArr U.fn p))
        ((arr_evalApp (hA j) n rfl (m, D.tensor (D.unit 0) ((A j).value (l, D.unit 0) m))).trans
          (congrArg (fun s => arr (B := modules (hA j)) (evaluation (hA j) (m, s) n))
            (D.unit_tensor _)))
    · exact (congrArg (mapFun (valueFun (hA i) g)) (cell_kernel_eval b hU hV ρ m
        (l, D.unit 0))).trans ((cell_actMap _ (ρ l m).hom g).trans (Cells.tensorRight_unit D _))
  · refine (Cells.mapFun_right _ _ _).trans ((DFunLike.congr_fun (right_of_arr
      (congrArg (mapArr (valueFun (hA i) g)) (arr_multiple_one b l))) _).trans
        (congrArg _ ?_))
    exact congrArg (fun x => mapFun (valueFun (hA i) g) (mapFun U.fn x)) (cell_nat_evaluation l m n)
  · refine (Cells.mapFun_left _ _ _).trans ((DFunLike.congr_fun (left_of_arr ?_) _).trans
      (congrArg _ ?_))
    · exact congrArg (fun s => arr (ModuleHom.app (multiple b (n, s)) g))
        ((D.unit_tensor _).trans (congrArg (D.tensor _) (D.unit_tensor _)))
    · exact congrArg (fun x => mapFun (valueFun (hA i) g) (mapFun V.fn x))
        (cell_nat_evaluation l m n)
  · refine (Cells.mapFun_right _ _ _).trans ((DFunLike.congr_fun (right_of_arr
      (congrArg (mapArr (valueFun (hA i) g)) (arr_arrow_evaluation V l n))) _).trans
        (congrArg _ ?_))
    refine (congrArg (mapFun (valueFun (hA i) g)) (cell_kernel_nat b hU hV ρ n
      ((evalTrans hA m rfl).app (l, D.unit 0)))).trans ((mapFun_actSwap (hA i) _ (b n) g).trans ?_)
    exact cross_of_arr _ (arr_app_evalApp (hA j) m rfl (l, D.unit 0) n)
  · refine (Cells.mapFun_left _ _ _).trans ((DFunLike.congr_fun (left_of_arr ?_) _).trans
      (congrArg _ ?_))
    · exact congrArg (fun p => mapArr (valueFun (hA i) g) (mapArr U.fn p))
        ((arr_wordFun (hA j) n rfl _).trans (congrArg (mapArr (freeFun n (hA j)))
          (arr_app_evalApp (hA j) m rfl (l, D.unit 0) n)))
    · exact (congrArg (mapFun (valueFun (hA i) g)) (cell_kernel_eval b hU hV ρ n
        (l, D.unit 0))).trans ((cell_actMap _ (ρ l n).hom g).trans (Cells.tensorRight_unit D _))

variable {b ρ} in
include hU hV in
/-- **1-morphisms between values at free left modules of rank one are transformations** if they are
natural for the evaluations. -/
theorem exists_trans (h : IsAssociative b ρ) :
    ∃ T : ActedFamily.Trans U V, (∀ l, T.app (l, D.unit 0) = b l) ∧ ∀ l m,
      Cells.cell (T.nat (evaluation (hA j) (l, D.unit 0) m)).hom = Cells.cell (ρ l m).hom := by
  have h₁ (m : G j) {X Y : (moduleFamily hA).hom j} (p : X ⟶ Y) :
      (kernel b hU hV ρ).IsNatural _ ((kernel b hU hV ρ).nat m p) := by
    refine (isNatural_freeSwap b hU hV ρ m (((D.left (D.unit 0)).map _ _).obj
      (ModuleHom.app p m))).congr rfl rfl HEq.rfl ?_
    exact (cell_freeSwap b m _).trans ((cell_actSwap_congr (hA i) (leftArr_unit D _) rfl).trans
      (cell_kernel_nat b hU hV ρ m p).symm)
  have h₂ (m : G j) (X : (moduleFamily hA).hom j) :
      (kernel b hU hV ρ).IsNatural _ ((kernel b hU hV ρ).eval m X) := by
    obtain ⟨n, hn, e⟩ := (isActed_kernel b hU hV ρ).exists_act
      (isNatural_evaluation b hU hV ρ h X.1 m) X.2
    obtain ⟨e₁, e₂, e₃⟩ := Quiver.Total.mk.inj (arr_evalTrans m X).symm
    exact hn.congr e₁ e₂ e₃ (e.trans ((congrArg (mapFun ((moduleFamily hA).fn X.2))
      ((cell_kernel_eval b hU hV ρ m (X.1, D.unit 0)).trans
        (cell_act_unit (hA i) (ρ X.1 m).hom))).trans (cell_kernel_eval b hU hV ρ m X).symm))
  have h₃ (X : (moduleFamily hA).hom j) : ∃ (m : G j) (σ : X ⟶ (word hA m (D.unit 0) m).obj X),
      Nonempty (σ ≫ (evalTrans hA m rfl).app X ≅ 𝟙 X) ∧
        ∃ n, (kernel b hU hV ρ).IsNatural σ n := by
    obtain ⟨u, e⟩ := exists_free_section (hA j) X
    exact ⟨X.1, (A j).freeHom X.1 (castArr u rfl (D.unit_tensor _).symm), nonempty_section_of_arr
      (congrArg (mapArr (freeFun X.1 (hA j))) (arr_castArr u rfl (D.unit_tensor _).symm).symm)
      (arr_evalApp (hA j) X.1 rfl X).symm e, _, isNatural_freeSwap b hU hV ρ X.1 _⟩
  have h₄ {r s : D.hom 0 0} (φ : r ⟶ s) (X : (moduleFamily hA).hom j) :
      ∃ n, (kernel b hU hV ρ).IsNatural ((moduleFamily hA).edge φ X) n ∧ Cells.cell n.hom =
        Cells.cell ((moduleFamily hA).swap φ ((kernel b hU hV ρ).app X)).hom :=
    ⟨freeSwap b X.1 (((D.left X.2).map r s).obj φ), isNatural_freeSwap b hU hV ρ X.1 _,
      (cell_freeSwap b X.1 _).trans ((cell_actSwap_left (hA i) φ X.2 (b X.1)).trans
        (cell_actSwap_congr (hA i) rfl (arr_multiple b X).symm))⟩
  obtain ⟨T, hT, hT'⟩ := (isActed_kernel b hU hV ρ).exists_trans h₁ h₂ h₃ h₄
  refine ⟨T, fun l => (hT _).trans (eq_of_arr (arr_multiple_one b l)), fun l m => ?_⟩
  obtain ⟨e₁, e₂, e₃⟩ := Quiver.Total.mk.inj (arr_evalApp (hA j) m rfl (l, D.unit 0)).symm
  exact (T.cell_nat_heq e₁ e₂ e₃).trans ((hT' m (l, D.unit 0)).trans
    ((cell_kernel_eval b hU hV ρ m _).trans (cell_act_unit (hA i) (ρ l m).hom)))

end Algebroid

end FurtherProofs.MultifusionClassification
