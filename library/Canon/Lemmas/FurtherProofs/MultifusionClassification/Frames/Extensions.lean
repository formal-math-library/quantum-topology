/-
Transformations that commute with an action from their values on covers.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Composites
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Kernels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.RightAction

/-!
# Kernels that commute with an action

Let strict 2-functors that commute with an action have transformations to the identity.  Kernels on
these covers that commute with the action are transformations if the covers have sections.

## Main definitions

* `ActedFamily.covers P ε`: transformations to the identity as covers.
* `ActedFamily.IsActed K`: the kernel `K` commutes with the action.

## Main results

* `ActedFamily.IsActed.exists_trans`: such kernels are transformations.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid.ModuleHom (cell_of_cell left_id_of_eq right_id_of_eq)
open Cells (left right mapFun left_heq right_heq)
open CoherentSections (isUnit_cell)
open LinearTwoCat (map_obj_heq)

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j : ι} {J : Type v}

/-- Transformations to the identity as covers. -/
def covers (P : J → M.Fun j j) (ε : ∀ m, Trans (P m) (Fun.id M j)) : Covers (M.hom j) J where
  obj m := (P m).obj
  fn m := (P m).fn
  ε m := (ε m).app
  nat m _ _ p := (ε m).nat p
  natural m _ _ _ _ θ := (ε m).cell_natural θ
  nat_comp m _ _ _ p q := (ε m).nat_comp p q

variable {P : J → M.Fun j j} {ε : ∀ m, Trans (P m) (Fun.id M j)} {U V : M.Fun i j}

/-- A kernel commutes with the action. -/
structure IsActed (K : Kernel (covers P ε) U.fn V.fn) : Prop where
  /-- The 1-morphisms commute with vertices. -/
  app_act (r : S) (x : M.hom j) : K.app (M.act r x) ≍ ((M.fn r).map _ _).obj (K.app x)
  /-- The naturality on the covers commutes with vertices. -/
  nat_act (r : S) (m : J) {x y : M.hom j} (p : x ⟶ y) :
    Cells.cell (K.nat m (((M.fn r).map x y).obj p)).hom =
      mapFun (M.fn r) (Cells.cell (K.nat m p).hom)
  /-- The naturality for the maps from the covers commutes with vertices. -/
  eval_act (r : S) (m : J) (x : M.hom j) :
    Cells.cell (K.eval m (M.act r x)).hom = mapFun (M.fn r) (Cells.cell (K.eval m x).hom)

variable {K : Kernel (covers P ε) U.fn V.fn}

/-- The naturality of a kernel commutes with the action. -/
theorem IsActed.isNatural_act (hK : IsActed K) {x y : M.hom j} {p : x ⟶ y}
    {n : K.app x ≫ (V.fn.map x y).obj p ≅ (U.fn.map x y).obj p ≫ K.app y} (h : K.IsNatural p n)
    (r : S) {n' : K.app (M.act r x) ≫ (V.fn.map _ _).obj (((M.fn r).map x y).obj p) ≅
      (U.fn.map _ _).obj (((M.fn r).map x y).obj p) ≫ K.app (M.act r y)}
    (e : Cells.cell n'.hom = mapFun (M.fn r) (Cells.cell n.hom)) :
    K.IsNatural (((M.fn r).map x y).obj p) n' := by
  intro m
  have h' := congrArg (mapFun (M.fn r)) (h m)
  simp only [map_mul] at h'
  have e₁ {a b : M.hom j} (q : a ⟶ b) (W : M.Fun i j) : right ((W.fn.map _ _).obj
      (((M.fn r).map a b).obj q)) = right (((M.fn r).map _ _).obj ((W.fn.map a b).obj q)) :=
    right_heq (W.obj_act r a) (W.obj_act r b) (W.fn_act_obj r q)
  have e₂ (W : M.Fun i j) (a : M.hom j) : (W.fn.map _ _).obj ((ε m).app (M.act r a)) ≍
      ((M.fn r).map _ _).obj ((W.fn.map _ _).obj ((ε m).app a)) :=
    (map_obj_heq W.fn ((P m).obj_act r a) rfl ((ε m).app_act r a)).trans (W.fn_act_obj r _)
  have e₃ (W : M.Fun i j) (a : M.hom j) : W.obj ((P m).obj (M.act r a)) =
      M.act r (W.obj ((P m).obj a)) := (congrArg W.obj ((P m).obj_act r a)).trans (W.obj_act r _)
  have e₄ : (U.fn.map _ _).obj (((P m).fn.map _ _).obj (((M.fn r).map x y).obj p)) ≍
      ((M.fn r).map _ _).obj ((U.fn.map _ _).obj (((P m).fn.map x y).obj p)) :=
    (map_obj_heq U.fn ((P m).obj_act r x) ((P m).obj_act r y) ((P m).fn_act_obj r p)).trans
      (U.fn_act_obj r _)
  have e₅ {a b : M.hom j} (h : a = b) : K.app a ≍ K.app b := by
    subst h
    rfl
  have e₆ : K.app ((P m).obj (M.act r x)) ≍ ((M.fn r).map _ _).obj (K.app ((P m).obj x)) :=
    (e₅ ((P m).obj_act r x)).trans (hK.app_act r _)
  have e₇ (W : M.Fun i j) : mapFun W.fn (Cells.cell ((ε m).nat (((M.fn r).map x y).obj p)).hom) =
      mapFun (M.fn r) (mapFun W.fn (Cells.cell ((ε m).nat p).hom)) :=
    (congrArg (mapFun W.fn) ((ε m).nat_act r p)).trans (W.mapFun_act r _)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).trans (h'.trans
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).symm)
  · exact (congrArg₂ (fun f t => f t) (e₁ p V) (hK.eval_act r m x)).trans
      (Cells.mapFun_right _ _ _).symm
  · exact (congrArg₂ (fun f t => f t) (left_heq (e₃ U x) (U.obj_act r x) (e₂ U x)) e).trans
      (Cells.mapFun_left _ _ _).symm
  · exact (congrArg₂ (fun f t => f t) (right_heq (U.obj_act r y) (V.obj_act r y) (hK.app_act r y))
      (e₇ U)).trans (Cells.mapFun_right _ _ _).symm
  · exact (congrArg₂ (fun f t => f t) (left_heq (e₃ U x) (e₃ V x) e₆) (e₇ V)).trans
      (Cells.mapFun_left _ _ _).symm
  · exact (congrArg₂ (fun f t => f t) (right_heq (e₃ V y) (V.obj_act r y) (e₂ V y))
      (hK.nat_act r m p)).trans (Cells.mapFun_right _ _ _).symm
  · exact (congrArg₂ (fun f t => f t) (left_heq (e₃ U x) (e₃ U y) e₄) (hK.eval_act r m y)).trans
      (Cells.mapFun_left _ _ _).symm

/-- Kernels that are natural at a 1-morphism are natural at its products. -/
theorem IsActed.exists_act (hK : IsActed K) {x y : M.hom j} {p : x ⟶ y}
    {n : K.app x ≫ (V.fn.map x y).obj p ≅ (U.fn.map x y).obj p ≫ K.app y} (h : K.IsNatural p n)
    (r : S) : ∃ n', K.IsNatural (((M.fn r).map x y).obj p) n' ∧
      Cells.cell n'.hom = mapFun (M.fn r) (Cells.cell n.hom) := by
  let n' := castIso (((M.fn r).map _ _).mapIso n)
    (f' := K.app (M.act r x) ≫ (V.fn.map _ _).obj (((M.fn r).map x y).obj p))
    (g' := (U.fn.map _ _).obj (((M.fn r).map x y).obj p) ≫ K.app (M.act r y))
    ((congrArg arr ((M.fn r).map_comp _ _)).trans (arr_comp
      (arr_eq_of_heq (U.obj_act r x) (V.obj_act r x) (hK.app_act r x)).symm
      (arr_eq_of_heq (V.obj_act r x) (V.obj_act r y) (V.fn_act_obj r p)).symm))
    ((congrArg arr ((M.fn r).map_comp _ _)).trans (arr_comp
      (arr_eq_of_heq (U.obj_act r x) (U.obj_act r y) (U.fn_act_obj r p)).symm
      (arr_eq_of_heq (U.obj_act r y) (V.obj_act r y) (hK.app_act r y)).symm))
  have e : Cells.cell n'.hom = mapFun (M.fn r) (Cells.cell n.hom) :=
    cell_of_cell (cell_castIso_hom _ _ _)
  exact ⟨n', hK.isNatural_act h r e, e⟩

/-- **Kernels are transformations.** -/
theorem IsActed.exists_trans (hK : IsActed K)
    (h₁ : ∀ (m : J) {x y : M.hom j} (p : x ⟶ y), K.IsNatural _ (K.nat m p))
    (h₂ : ∀ (m : J) (x : M.hom j), K.IsNatural _ (K.eval m x))
    (h₃ : ∀ x : M.hom j, ∃ (m : J) (σ : x ⟶ (P m).obj x), Nonempty (σ ≫ (ε m).app x ≅ 𝟙 x) ∧
      ∃ n, K.IsNatural σ n)
    (h₄ : ∀ {r s : S} (φ : r ⟶ s) (x : M.hom j), ∃ n, K.IsNatural (M.edge φ x) n ∧
      Cells.cell n.hom = Cells.cell (M.swap φ (K.app x)).hom) :
    ∃ T : Trans U V, (∀ x, T.app x = K.app x) ∧
      ∀ m x, Cells.cell (T.nat ((ε m).app x)).hom = Cells.cell (K.eval m x).hom := by
  have h {x y : M.hom j} (p : x ⟶ y) : ∃ n, K.IsNatural p n := by
    obtain ⟨m, σ, ⟨e⟩, h⟩ := h₃ x
    exact Kernel.exists_isNatural h₁ h₂ e h p
  choose N hN using @h
  have h' {x y : M.hom j} {p : x ⟶ y} {n} (h : K.IsNatural p n) : N p = n := by
    obtain ⟨m, σ, ⟨e⟩, -⟩ := h₃ x
    exact (hN p).unique h e
  have hc {x y z : M.hom j} (p : x ⟶ y) (q : y ⟶ z) : Cells.cell (N (p ≫ q)).hom =
      right ((V.fn.map y z).obj q) (Cells.cell (N p).hom) *
        left ((U.fn.map x y).obj p) (Cells.cell (N q).hom) := by
    obtain ⟨n, hn, e⟩ := (hN p).exists_comp (hN q)
    rw [h' hn, e]
  refine ⟨{ app := K.app
            nat := N
            natural := fun {x y p q} θ => Cells.cell_injective ?_
            nat_id := fun x => ?_
            nat_comp := hc
            app_act := hK.app_act
            nat_act := fun r {x y} p => ?_
            nat_edge := fun φ x => ?_ }, fun _ => rfl, fun m x => ?_⟩
  · obtain ⟨m, σ, ⟨e⟩, -⟩ := h₃ x
    rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell]
    exact (hN p).natural (hN q) e θ
  · have e : Cells.cell (N (𝟙 x ≫ 𝟙 x)).hom = Cells.cell (N (𝟙 x)).hom := by rw [Strict.comp_id]
    have e₁ := (DFunLike.congr_fun (congrArg right (V.fn.map_id x)) _).trans
      (right_id_of_eq rfl (N (𝟙 x)).hom)
    have e₂ := (DFunLike.congr_fun (congrArg left (U.fn.map_id x)) _).trans
      (left_id_of_eq rfl (N (𝟙 x)).hom)
    rw [hc, e₁, e₂] at e
    exact (isUnit_cell (N (𝟙 x))).mul_left_cancel (e.trans (mul_one _).symm)
  · obtain ⟨n, hn, e⟩ := hK.exists_act (hN p) r
    rw [h' hn, e]
  · obtain ⟨n, hn, e⟩ := h₄ φ x
    rw [h' hn, e]
  · exact congrArg (fun n => Cells.cell n.hom) (h' (h₂ m x))

end ActedFamily

end FurtherProofs.MultifusionClassification
