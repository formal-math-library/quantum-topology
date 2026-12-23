/-
Transformations of identities that are isomorphic to respected endomorphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Commutant

/-!
# Multipliers of linear 2-categories with an action

A multiplier consists of transformations of the identities that commute with the action.  They are
isomorphic to endomorphisms which all strict 2-functors preserve, and so they commute with these up
to isomorphism: these isomorphisms are the half-braidings of an element of the centre.

## Main definitions

* `ActedFamily.Multiplier M`: multipliers.
* `ActedFamily.Multiplier.half h`: the half-braiding with a compatible strict 2-functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

/-- The element of an isomorphism followed by that of its inverse is trivial. -/
theorem cell_hom_mul_inv {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    cell e.hom * cell e.inv = 1 := by
  rw [← cell_comp, Iso.hom_inv_id, cell_id]

/-- The element of the inverse of an isomorphism followed by that of it is trivial. -/
theorem cell_inv_mul_hom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    cell e.inv * cell e.hom = 1 := by
  rw [← cell_comp, Iso.inv_hom_id, cell_id]

/-- A computation in a monoid. -/
private theorem mul_mul_eq {N : Type*} [Monoid N] {a b b' s u v w z z' : N} (h₁ : a * s = v * w)
    (h₂ : b' * s = u * z') (h₃ : b * b' = 1) (h₄ : z' * z = 1) : a * b * u = v * (w * z) :=
  calc
    a * b * u = a * b * (u * z') * z := by simp only [mul_assoc, h₄, mul_one]
    _ = a * (b * b') * (s * z) := by rw [← h₂]; simp only [mul_assoc]
    _ = v * (w * z) := by rw [h₃, mul_one, ← mul_assoc, h₁, mul_assoc]

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j l : ι}

namespace Trans

variable (F : Trans (Fun.id M i) (Fun.id M i)) {x y : M.hom i} (p : x ⟶ y)

/-- The component of a transformation of the identity. -/
def value (x : M.hom i) : x ⟶ x := F.app x

/-- The naturality of a transformation of the identity. -/
def swap : F.value x ≫ p ≅ p ≫ F.value y := F.nat p

end Trans

variable (M) in
/-- A *multiplier*: transformations of the identities that commute with the action, and that are
isomorphic to endomorphisms which all strict 2-functors and transformations respect. -/
structure Multiplier where
  /-- The transformations of the identities. -/
  trans (i : ι) : Trans (Fun.id M i) (Fun.id M i)
  /-- The endomorphisms. -/
  obj {i : ι} (x : M.hom i) : x ⟶ x
  /-- The isomorphisms. -/
  iso {i : ι} (x : M.hom i) : (trans i).value x ≅ obj x
  /-- The endomorphisms are natural. -/
  swap {i : ι} {x y : M.hom i} (p : x ⟶ y) : p ≫ obj y ≅ obj x ≫ p
  /-- The isomorphisms are natural. -/
  natural {i : ι} {x y : M.hom i} (p : x ⟶ y) : right p (cell (iso x).hom) * cell (swap p).inv =
    cell ((trans i).swap p).hom * left p (cell (iso y).hom)
  /-- Strict 2-functors preserve the endomorphisms. -/
  map_obj {i j : ι} (U : M.Fun i j) (x : M.hom j) : (U.fn.map x x).obj (obj x) = obj (U.obj x)
  /-- Strict 2-functors preserve the naturality. -/
  map_swap {i j : ι} (U : M.Fun i j) {x y : M.hom j} (p : x ⟶ y) :
    mapFun U.fn (cell (swap p).hom) = cell (swap ((U.fn.map x y).obj p)).hom
  /-- Transformations respect the endomorphisms. -/
  nat_obj {i j : ι} {U V : M.Fun i j} (F : Trans U V) (x : M.hom j) :
    cell (F.nat (obj x)).hom = cell (swap (F.app x)).hom

namespace Multiplier

variable (C : M.Multiplier) (U : M.Fun i j)

/-- The comparison of a multiplier with a strict 2-functor. -/
def halfApp (x : M.hom j) :
    (C.trans i).value (U.obj x) ≅ (U.fn.map x x).obj ((C.trans j).value x) :=
  C.iso (U.obj x) ≪≫ eqToIso (C.map_obj U x).symm ≪≫ (U.fn.map x x).mapIso (C.iso x).symm

/-- The comparison, in words. -/
theorem cell_halfApp (x : M.hom j) : cell (C.halfApp U x).hom =
    cell (C.iso (U.obj x)).hom * mapFun U.fn (cell (C.iso x).inv) := by
  rw [halfApp, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, eqToIso.hom, cell_eqToHom,
    one_mul, mapFun_cell]
  rfl

/-- Strict 2-functors preserve the inverse of the naturality. -/
theorem map_swap_inv {x y : M.hom j} (p : x ⟶ y) :
    mapFun U.fn (cell (C.swap p).inv) = cell (C.swap ((U.fn.map x y).obj p)).inv := by
  refine left_inv_eq_right_inv ?_ (cell_hom_mul_inv _)
  rw [← C.map_swap, ← map_mul, cell_inv_mul_hom, map_one]

/-- The comparison is natural. -/
theorem halfApp_natural {x y : M.hom j} (p : x ⟶ y) :
    right ((U.fn.map x y).obj p) (cell (C.halfApp U x).hom) *
        mapFun U.fn (cell ((C.trans j).swap p).hom) =
      cell ((C.trans i).swap ((U.fn.map x y).obj p)).hom *
        left ((U.fn.map x y).obj p) (cell (C.halfApp U y).hom) := by
  have h₂ := congrArg (mapFun U.fn) (C.natural p)
  rw [map_mul, map_mul, mapFun_left, mapFun_right, map_swap_inv, ← mapFun_cell,
    ← mapFun_cell] at h₂
  rw [cell_halfApp, cell_halfApp, map_mul, map_mul]
  refine mul_mul_eq (C.natural ((U.fn.map x y).obj p)) h₂ ?_ ?_
  · rw [← map_mul, ← map_mul, cell_inv_mul_hom, map_one, map_one]
  · rw [← map_mul, ← map_mul, cell_hom_mul_inv, map_one, map_one]

/-- The comparison is natural in the 2-functor. -/
theorem halfApp_trans {U V : M.Fun i j} (F : Trans U V) (x : M.hom j) :
    right (F.app x) (cell (C.halfApp U x).hom) * cell (F.nat ((C.trans j).value x)).inv =
      cell ((C.trans i).swap (F.app x)).hom * left (F.app x) (cell (C.halfApp V x).hom) := by
  have h := F.cell_natural (C.iso x).hom
  rw [C.nat_obj, ← mapFun_cell, ← mapFun_cell] at h
  have h₂ := congrArg (fun t => cell (F.nat ((C.trans j).value x)).inv * t *
    cell (C.swap (F.app x)).inv) h
  simp only [mul_assoc, cell_hom_mul_inv, mul_one] at h₂
  rw [← mul_assoc (cell (F.nat _).inv) (cell (F.nat _).hom), cell_inv_mul_hom, one_mul] at h₂
  rw [cell_halfApp, cell_halfApp, map_mul, map_mul]
  refine mul_mul_eq (C.natural (F.app x)) h₂.symm ?_ ?_
  · rw [← map_mul, ← map_mul, cell_inv_mul_hom, map_one, map_one]
  · rw [← map_mul, ← map_mul, cell_hom_mul_inv, map_one, map_one]

/-- The comparison with a composite. -/
theorem cell_halfApp_comp (V : M.Fun j l) (x : M.hom l) : cell (C.halfApp (U.comp V) x).hom =
    cell (C.halfApp U (V.obj x)).hom * mapFun U.fn (cell (C.halfApp V x).hom) := by
  rw [cell_halfApp, cell_halfApp, cell_halfApp, map_mul, mul_assoc, ← mul_assoc (mapFun U.fn _),
    ← map_mul, cell_inv_mul_hom, map_one, one_mul]
  rfl

/-- The comparison is natural in the multiplier. -/
theorem halfApp_hom {C C' : M.Multiplier} {x : M.hom j}
    {a : (C.trans j).value x ⟶ (C'.trans j).value x}
    {b : C.obj x ⟶ C'.obj x} (h : a ≫ (C'.iso x).hom = (C.iso x).hom ≫ b)
    {a' : (C.trans i).value (U.obj x) ⟶ (C'.trans i).value (U.obj x)}
    {b' : C.obj (U.obj x) ⟶ C'.obj (U.obj x)}
    (h' : a' ≫ (C'.iso (U.obj x)).hom = (C.iso (U.obj x)).hom ≫ b')
    (hU : mapFun U.fn (cell b) = cell b') :
    cell a' * cell (C'.halfApp U x).hom = cell (C.halfApp U x).hom * mapFun U.fn (cell a) := by
  have e : (C.iso x).inv ≫ a = b ≫ (C'.iso x).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  have e' := congrArg cell h'
  have e := congrArg (fun t => mapFun U.fn (cell t)) e
  simp only [cell_comp, map_mul] at e e'
  rw [cell_halfApp, cell_halfApp, mul_assoc, e, hU, ← mul_assoc, ← mul_assoc, e']

/-- The comparison of a composite of multipliers. -/
theorem halfApp_mul {C C' C'' : M.Multiplier} {x : M.hom j}
    (h : cell (C''.iso x).hom = right ((C'.trans j).value x) (cell (C.iso x).hom) *
      left (C.obj x) (cell (C'.iso x).hom))
    (h' : cell (C''.iso (U.obj x)).hom = right ((C'.trans i).value (U.obj x))
      (cell (C.iso (U.obj x)).hom) * left (C.obj (U.obj x)) (cell (C'.iso (U.obj x)).hom)) :
    cell (C''.halfApp U x).hom =
      right ((C'.trans i).value (U.obj x)) (cell (C.halfApp U x).hom) *
        left ((U.fn.map x x).obj ((C.trans j).value x)) (cell (C'.halfApp U x).hom) := by
  have e : cell (C''.iso x).inv = left (C.obj x) (cell (C'.iso x).inv) *
      right ((C'.trans j).value x) (cell (C.iso x).inv) := by
    refine left_inv_eq_right_inv (cell_inv_mul_hom _) ?_
    rw [h, mul_assoc, ← mul_assoc (left _ _), ← map_mul, cell_hom_mul_inv, map_one, one_mul,
      ← map_mul, cell_hom_mul_inv, map_one]
  have e' := exchange ((U.fn.map x x).map (C.iso x).inv) (C'.halfApp U x).hom
  rw [cell_halfApp C'', h', e, cell_halfApp C, map_mul, map_mul (right _), mul_assoc, mul_assoc,
    mapFun_cell U.fn (C.iso x).inv, ← e', cell_halfApp C', map_mul, mapFun_left, mapFun_right,
    congrArg left (C.map_obj U x), mapFun_cell U.fn (C'.iso x).inv, mul_assoc]

/-- The comparison commutes with the action if the isomorphisms do so up to elements which the
2-functor preserves. -/
theorem halfApp_act {r : S} {x : M.hom j} {e : Cells (M.hom j)}
    (h : cell (C.iso (M.act r x)).hom = mapFun (M.fn r) (cell (C.iso x).hom) * e)
    (h' : cell (C.iso (M.act r (U.obj x))).hom =
      mapFun (M.fn r) (cell (C.iso (U.obj x)).hom) * mapFun U.fn e) :
    cell (C.halfApp U (M.act r x)).hom = mapFun (M.fn r) (cell (C.halfApp U x).hom) := by
  have h₁ := congrArg (mapFun U.fn) (cell_hom_mul_inv (C.iso (M.act r x)))
  have h₂ := congrArg (fun t => mapFun (M.fn r) (mapFun U.fn t)) (cell_inv_mul_hom (C.iso x))
  simp only [map_mul, map_one, h, U.mapFun_act] at h₁ h₂
  rw [cell_halfApp, cell_halfApp, U.obj_act, h', map_mul, mul_assoc, ← one_mul (mapFun U.fn e * _),
    ← h₂, mul_assoc (mapFun _ _), ← mul_assoc (mapFun (M.fn r) (mapFun U.fn (cell (C.iso x).hom))),
    h₁, mul_one]

/-- A multiplier is *compatible* with a strict 2-functor if the comparison commutes with the
action. -/
def IsCompatible : Prop :=
  ∀ (r : S) (x : M.hom j), cell (C.halfApp U (M.act r x)).hom =
    mapFun (M.fn r) (cell (C.halfApp U x).hom)

variable {C U} in
/-- The half-braiding of a multiplier with a strict 2-functor. -/
def half (h : C.IsCompatible U) : (C.trans i).after U ≅ Trans.under U (C.trans j) :=
  Trans.isoMk (C.halfApp U) (fun p => (congrArg (_ * ·) (Trans.cell_underNat U (C.trans j) p)).trans
    (C.halfApp_natural U p)) h

end Multiplier

end ActedFamily

end FurtherProofs.MultifusionClassification
