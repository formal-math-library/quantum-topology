/-
Modifications of free left modules from their values at the units.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.EdgeLaws
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeSections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Kernels

/-!
# Modifications from their values at the units

Let `F` and `F'` be transformations between strict 2-functors of free left modules that commute with
the action on the right.  2-morphisms from `F` to `F'` at the free left modules on the unit that are
natural at the evaluations extend to a modification.

## Main definitions

* `ActedFamily.IsNaturalAt Γ p`: the 2-morphisms `Γ` are natural at the 1-morphism `p`.
* `Algebroid.extend κ`: the extension of `κ` by the action on the right.

## Main results

* `Algebroid.extend_mem_modifications`: the extension is a modification.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorRight mapFun left_comp_apply right_comp_apply left_right_apply)
open CoherentSections (isUnit_cell)

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j : ι} {U V : M.Fun i j} {F F' : Trans U V}
  {Γ : ∀ x, F.app x ⟶ F'.app x} {x y z x' y' : M.hom j}

/-- The 2-morphisms `Γ` are natural at the 1-morphism `p`. -/
def IsNaturalAt (Γ : ∀ x, F.app x ⟶ F'.app x) (p : x ⟶ y) : Prop :=
  right ((V.fn.map x y).obj p) (Cells.cell (Γ x)) * Cells.cell (F'.nat p).hom =
    Cells.cell (F.nat p).hom * left ((U.fn.map x y).obj p) (Cells.cell (Γ y))

/-- Naturality depends only on the 1-morphism with its ends. -/
theorem IsNaturalAt.of_arr {p : x ⟶ y} {p' : x' ⟶ y'} (h : IsNaturalAt Γ p) (e : arr p = arr p') :
    IsNaturalAt Γ p' := by
  cases e
  exact h

/-- Naturality at isomorphic 1-morphisms. -/
theorem IsNaturalAt.of_iso {p q : x ⟶ y} (hp : IsNaturalAt Γ p) (e : q ≅ p) : IsNaturalAt Γ q := by
  refine ((isUnit_cell e.symm).map ((left (F.app x)).comp (mapFun V.fn))).mul_left_cancel ?_
  have h₁ := Cells.exchange (Γ x) ((V.fn.map x y).map e.inv)
  have h₂ := Cells.exchange ((U.fn.map x y).map e.inv) (Γ y)
  change left (F.app x) (Cells.cell ((V.fn.map x y).map e.inv)) * _ =
    left (F.app x) (Cells.cell ((V.fn.map x y).map e.inv)) * _
  rw [← mul_assoc, h₁, mul_assoc, F'.cell_natural, ← mul_assoc, hp, mul_assoc, h₂, ← mul_assoc,
    ← F.cell_natural, mul_assoc]

/-- Naturality at a composite. -/
theorem IsNaturalAt.comp {p : x ⟶ y} {q : y ⟶ z} (hp : IsNaturalAt Γ p) (hq : IsNaturalAt Γ q) :
    IsNaturalAt Γ (p ≫ q) := by
  rw [IsNaturalAt, F.nat_comp, F'.nat_comp, V.fn.map_comp, U.fn.map_comp, right_comp_apply,
    left_comp_apply, ← mul_assoc, ← map_mul, hp, map_mul, mul_assoc, mul_assoc, ← left_right_apply,
    ← map_mul, hq, map_mul]

/-- Naturality at the second factor of a composite if the first has a section. -/
theorem IsNaturalAt.of_comp {p : x ⟶ y} {q : y ⟶ z} (hp : IsNaturalAt Γ p)
    (h : IsNaturalAt Γ (p ≫ q)) {s : y ⟶ x} (hs : Nonempty (s ≫ p ≅ 𝟙 y)) : IsNaturalAt Γ q := by
  obtain ⟨e⟩ := nonempty_section_map U.fn hs
  rw [IsNaturalAt, F.nat_comp, F'.nat_comp, V.fn.map_comp, U.fn.map_comp, right_comp_apply,
    left_comp_apply, ← mul_assoc, ← map_mul, hp, map_mul, mul_assoc, mul_assoc, ← left_right_apply,
    ← map_mul, ← map_mul] at h
  have h' := ((isUnit_cell (F.nat p)).map _).mul_left_cancel h
  rw [Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp] at h'
  rw [IsNaturalAt, Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp,
    eq_of_left_eq e h']

/-- Naturality at products with an object. -/
theorem IsNaturalAt.act {p : x ⟶ y} (h : IsNaturalAt Γ p) (r : S)
    (hΓ : ∀ x, Cells.cell (Γ (M.act r x)) = mapFun (M.fn r) (Cells.cell (Γ x))) :
    IsNaturalAt Γ (((M.fn r).map x y).obj p) := by
  have h₁ := congrArg (mapFun (M.fn r)) h
  rw [map_mul, map_mul, Cells.mapFun_right, Cells.mapFun_left] at h₁
  have e : right ((V.fn.map _ _).obj (((M.fn r).map x y).obj p)) =
      right (((M.fn r).map _ _).obj ((V.fn.map x y).obj p)) :=
    Cells.right_heq (V.obj_act r x) (V.obj_act r y)
      (LinearTwoCat.heq_obj (V.obj_act r x) (V.obj_act r y) (V.fn_act r x y) p)
  have e' : left ((U.fn.map _ _).obj (((M.fn r).map x y).obj p)) =
      left (((M.fn r).map _ _).obj ((U.fn.map x y).obj p)) :=
    Cells.left_heq (U.obj_act r x) (U.obj_act r y)
      (LinearTwoCat.heq_obj (U.obj_act r x) (U.obj_act r y) (U.fn_act r x y) p)
  rw [IsNaturalAt, hΓ, hΓ, F.nat_act, F'.nat_act, e, e']
  exact h₁

end ActedFamily

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {G : Type u} {A : Algebroid D G} (hA : A.IsCoherent)

/-- Products of free left modules with the unit on the right. -/
theorem actFun_unit (x : Cells (modules hA)) : mapFun (actFun hA (D.unit 0)) x = x := by
  refine DFunLike.congr_fun (g := MonoidHom.id _) (Cells.hom_ext fun {X Y p q} κ => ?_) x
  have e (X : modules hA) : actObj hA (D.unit 0) X = X := congrArg (Prod.mk X.1) (D.tensor_unit _)
  have h (p : X ⟶ Y) : act (D.unit 0) p ≍ p :=
    ModuleHom.heq_of_arr (e X) (e Y) (fun g => (arr_actApp _ p g).trans (rightArr_unit D _))
      fun g h => (cell_actNat _ p g h).trans (Cells.tensorRight_unit D _)
  exact ModuleHom.cell_congr (hA := hA) (e X) (e Y) (h p) (h q) fun g =>
    (cell_actMap _ κ g).trans (Cells.tensorRight_unit D _)

/-- Products of the free left module on the unit with a 1-morphism on the right. -/
theorem arr_actEdge_unit (l : G) {r s : D.hom 0 0} (φ : r ⟶ s) :
    arr (actEdge hA φ (l, D.unit 0)) = arr (B := modules hA) (A.freeHom l φ) :=
  congrArg (mapArr (freeFun l hA)) (leftArr_unit D (arr φ))

end

open ActedFamily

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent}
  {i j : ι} {U V : (moduleFamily hA).Fun i j} {T T' : Trans U V}

/-- Naturality at products with 1-morphisms on the right. -/
theorem isNaturalAt_edge {Γ : ∀ X, T.app X ⟶ T'.app X}
    (hΓ : ∀ (r : D.hom 0 0) (X : (moduleFamily hA).hom j), Cells.cell
      (Γ ((moduleFamily hA).act r X)) = mapFun ((moduleFamily hA).fn r) (Cells.cell (Γ X)))
    {r s : D.hom 0 0} (φ : r ⟶ s) (X : (moduleFamily hA).hom j) :
    IsNaturalAt Γ ((moduleFamily hA).edge φ X) := by
  have e : right ((V.fn.map _ _).obj ((moduleFamily hA).edge φ X)) =
      right ((moduleFamily hA).edge φ (V.obj X)) :=
    Cells.right_heq (V.obj_act r X) (V.obj_act s X) (V.fn_edge φ X)
  have e' : left ((U.fn.map _ _).obj ((moduleFamily hA).edge φ X)) =
      left ((moduleFamily hA).edge φ (U.obj X)) :=
    Cells.left_heq (U.obj_act r X) (U.obj_act s X) (U.fn_edge φ X)
  rw [IsNaturalAt, hΓ, hΓ, T.nat_edge, T'.nat_edge, e, e']
  exact cell_actSwap_map (hA i) φ (Γ X)

/-- Naturality in terms of the values of free left modules. -/
theorem isNaturalAt_of_values {Γ : ∀ X, T.app X ⟶ T'.app X} {X Y : (moduleFamily hA).hom j}
    {p : X ⟶ Y} (h : ∀ g, right (ModuleHom.app ((V.fn.map X Y).obj p) g)
      (Cells.cell (ModuleHom.component (Γ X) g)) *
        Cells.cell (ModuleHom.component (T'.nat p).hom g) =
      Cells.cell (ModuleHom.component (T.nat p).hom g) *
        left (ModuleHom.app ((U.fn.map X Y).obj p) g)
          (Cells.cell (ModuleHom.component (Γ Y) g))) : IsNaturalAt Γ p := by
  have e : Γ X ▷ (V.fn.map X Y).obj p ≫ (T'.nat p).hom =
      (T.nat p).hom ≫ (U.fn.map X Y).obj p ◁ Γ Y :=
    ext_valueFun (hA i) fun g => (Cells.cell_comp _ _).trans ((congrArg (· * _)
      (Cells.right_cell _ _).symm).trans ((h g).trans ((congrArg (_ * ·)
        (Cells.left_cell _ _)).trans (Cells.cell_comp _ _).symm)))
  rw [IsNaturalAt, Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp, e]

variable (κ : ∀ l : G j, T.app (l, D.unit 0) ⟶ T'.app (l, D.unit 0))

/-- The extension of 2-morphisms at the free left modules on the unit by the action on the right. -/
def extend (X : (moduleFamily hA).hom j) : T.app X ⟶ T'.app X :=
  have e (T : Trans U V) :
      arr ((((moduleFamily hA).fn X.2).map _ _).obj (T.app (X.1, D.unit 0))) = arr (T.app X) :=
    (arr_eq_of_heq (U.obj_act X.2 (X.1, D.unit 0)) (V.obj_act X.2 (X.1, D.unit 0))
      (T.app_act X.2 (X.1, D.unit 0))).symm.trans (congrArg (fun Y => arr (T.app Y))
        (congrArg (Prod.mk X.1) (D.unit_tensor X.2)))
  castCell ((((moduleFamily hA).fn X.2).map _ _).map (κ X.1)) (e T) (e T')

/-- The extension, in words. -/
theorem cell_extend (X : (moduleFamily hA).hom j) :
    Cells.cell (extend κ X) = mapFun ((moduleFamily hA).fn X.2) (Cells.cell (κ X.1)) :=
  cell_of_cell (cell_castCell _ _ _)

/-- The values of the extension, in words. -/
theorem cell_component_extend (X : (moduleFamily hA).hom j) (g : G i) :
    Cells.cell (ModuleHom.component (extend κ X) g) =
      tensorRight D X.2 (Cells.cell (ModuleHom.component (κ X.1) g)) :=
  (congrArg (mapFun (valueFun (hA i) g)) (cell_extend κ X)).trans (cell_actMap X.2 (κ X.1) g)

/-- The extension commutes with the action on the right. -/
theorem cell_extend_act (r : D.hom 0 0) (X : (moduleFamily hA).hom j) :
    Cells.cell (extend κ ((moduleFamily hA).act r X)) =
      mapFun ((moduleFamily hA).fn r) (Cells.cell (extend κ X)) := by
  rw [cell_extend, cell_extend]
  exact actFun_tensor (hA i) X.2 r _

/-- The extension at the free left modules on the unit. -/
theorem extend_unit (l : G j) : extend κ (l, D.unit 0) = κ l :=
  Cells.cell_injective ((cell_extend κ _).trans (actFun_unit (hA i) _))

/-- **Modifications from their values**: if 2-morphisms at the free left modules on the unit are
natural at the evaluations, then their extension is a modification. -/
theorem extend_mem_modifications
    (h : ∀ l m : G j, IsNaturalAt (extend κ) (evaluation (hA j) (l, D.unit 0) m)) :
    extend κ ∈ modifications T T' := by
  have hev (X : (moduleFamily hA).hom j) (m : G j) :
      IsNaturalAt (extend κ) (evaluation (hA j) X m) :=
    ((h X.1 m).act X.2 (cell_extend_act κ X.2)).of_arr (arr_evaluation (hA j) X.1 m X.2).symm
  have hfree (l : G j) {r s : D.hom 0 0} (u : r ⟶ s) : IsNaturalAt (extend κ)
      (x := (l, r)) (y := (l, s)) ((A j).freeHom l u) :=
    (isNaturalAt_edge (cell_extend_act κ) u (l, D.unit 0)).of_arr (arr_actEdge_unit (hA j) l u)
  refine mem_modifications (fun {X Y} p => ?_) (cell_extend_act κ)
  obtain ⟨u, e⟩ := exists_free_section (hA j) X
  exact (hev X X.1).of_comp (((hfree X.1 (ModuleHom.app p X.1)).comp (hev Y X.1)).of_iso
    (evalSwap (hA j) p X.1)) e

end Algebroid

end FurtherProofs.MultifusionClassification
