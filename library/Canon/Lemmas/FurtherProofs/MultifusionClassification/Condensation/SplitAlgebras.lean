/-
Split commutative monads on the unit of a linear Gray monoid.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Existence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Images
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Scalars
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeModules

/-!
# Split commutative monads on the unit

A commutative monad on the unit of a linear Gray monoid that splits gives a split monad on every
object.

## Main definitions

* `SplitAlgebra D`: split commutative monads on the unit.
* `SplitAlgebra.monAt`, `SplitAlgebra.freeAt`: their products with an object.

## Main results

* `SplitAlgebra.exists_splitAt`: the products with an object are a split monad.
* `SplitAlgebra.exists_scalar`: the monad acts by scalars on the object through which it splits.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell)
open CoherentSections (isUnit_cell)

/-- A split monad with other names for its objects. -/
theorem exists_codescent_rename {B : Type*} [Bicategory B] {a c a' c' : B} {p : a ⟶ a}
    {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} {l : a ⟶ c} (S : Codescent μ η l) (h : a = a') (h' : c = c') :
    ∃ (μ' : castArr p h h ≫ castArr p h h ⟶ castArr p h h) (η' : 𝟙 a' ⟶ castArr p h h)
      (S' : Codescent μ' η' (castArr l h h')), Cells.cell μ' = Cells.cell μ ∧
        Cells.cell η' = Cells.cell η ∧ Cells.cell S'.act = Cells.cell S.act := by
  subst h h'
  exact ⟨μ, η, S, rfl, rfl, rfl⟩

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {a b c d : D.hom 0 0} (f : a ⟶ b)

theorem left_left_unit : left (((D.left (D.unit 0)).map a b).obj f) = left f :=
  left_of_arr (leftArr_unit D (arr f))

theorem right_left_unit : right (((D.left (D.unit 0)).map a b).obj f) = right f :=
  right_of_arr (leftArr_unit D (arr f))

theorem left_right_unit : left (((D.right (D.unit 0)).map a b).obj f) = left f :=
  left_of_arr (rightArr_unit D (arr f))

theorem right_right_unit : right (((D.right (D.unit 0)).map a b).obj f) = right f :=
  right_of_arr (rightArr_unit D (arr f))

end

variable (D) in
/-- A commutative monad on the unit object of a linear Gray monoid that splits. -/
structure SplitAlgebra where
  /-- The monad. -/
  mon : D.unit 0 ⟶ D.unit 0
  /-- Its multiplication. -/
  mul : mon ≫ mon ⟶ mon
  /-- Its unit. -/
  one : 𝟙 (D.unit 0) ⟶ mon
  /-- It is commutative. -/
  comm : Cells.crossInv D mon mon * Cells.cell mul = Cells.cell mul
  /-- The object through which it splits. -/
  obj : D.hom 0 0
  /-- The free 1-morphism. -/
  free : D.unit 0 ⟶ obj
  /-- The splitting. -/
  split : Codescent mul one free

namespace SplitAlgebra

variable (S : SplitAlgebra D)

/-- The product of the monad with an object. -/
def monAt (s : D.hom 0 0) : s ⟶ s :=
  castArr (((D.right s).map _ _).obj S.mon) (D.unit_tensor s) (D.unit_tensor s)

/-- The product of the free 1-morphism with an object. -/
def freeAt (s : D.hom 0 0) : s ⟶ D.tensor S.obj s :=
  castArr (((D.right s).map _ _).obj S.free) (D.unit_tensor s) rfl

/-- The product of the monad with an object, with its ends. -/
theorem arr_monAt (s : D.hom 0 0) : arr (S.monAt s) = rightArr D s (arr S.mon) := arr_castArr _ _ _

/-- The product of the free 1-morphism with an object, with its ends. -/
theorem arr_freeAt (s : D.hom 0 0) : arr (S.freeAt s) = rightArr D s (arr S.free) :=
  arr_castArr _ _ _

/-- The products with an object are a split monad. -/
theorem exists_splitAt (s : D.hom 0 0) : ∃ (μ : S.monAt s ≫ S.monAt s ⟶ S.monAt s)
    (η : 𝟙 s ⟶ S.monAt s) (S' : Codescent μ η (S.freeAt s)),
    Cells.cell μ = tensorRight D s (Cells.cell S.mul) ∧
      Cells.cell η = tensorRight D s (Cells.cell S.one) ∧
        Cells.cell S'.act = tensorRight D s (Cells.cell S.split.act) := by
  let F := ShortProofs.WeakEquivalence.toPseudofunctor (D.right (i := 0) s)
  obtain ⟨μ, η, S', h₁, h₂, h₃⟩ := exists_codescent_rename (S.split.map F) (D.unit_tensor s) rfl
  refine ⟨μ, η, S', h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
  · exact (Cells.cell_comp _ _).trans ((congrArg (· * _) (Cells.cell_eqToHom
      ((D.right s).map_comp S.mon S.mon).symm)).trans (one_mul _))
  · exact (Cells.cell_comp _ _).trans ((congrArg (· * _) (Cells.cell_eqToHom
      ((D.right s).map_id _).symm)).trans (one_mul _))
  · exact (congrArg Cells.cell (S.split.map_act F)).trans ((Cells.cell_comp _ _).trans
      ((congrArg (· * _) (Cells.cell_eqToHom ((D.right s).map_comp S.mon S.free).symm)).trans
        (one_mul _)))

/-- Whiskering with the free 1-morphisms is faithful. -/
theorem freeAt_faithful {s t : D.hom 0 0} {g h : D.tensor S.obj s ⟶ t} (θ κ : g ⟶ h)
    (e : S.freeAt s ◁ θ = S.freeAt s ◁ κ) : θ = κ := by
  obtain ⟨_, _, S', -⟩ := S.exists_splitAt s
  exact S'.whiskerLeft_injective e

/-- Equivariant 2-morphisms are whiskered. -/
theorem exists_whiskerLeft_freeAt {s t : D.hom 0 0} {g h : D.tensor S.obj s ⟶ t}
    (φ : S.freeAt s ≫ g ⟶ S.freeAt s ≫ h)
    (hφ : right g (tensorRight D s (Cells.cell S.split.act)) * Cells.cell φ =
      left (S.monAt s) (Cells.cell φ) * right h (tensorRight D s (Cells.cell S.split.act))) :
    ∃ κ, S.freeAt s ◁ κ = φ := by
  obtain ⟨_, _, S', -, -, h'⟩ := S.exists_splitAt s
  refine S'.exists_whiskerLeft_eq φ (Cells.cell_injective ?_)
  rw [← h', Cells.left_cell, Cells.right_cell, Cells.right_cell] at hφ
  simp only [Cells.cell_comp, Cells.cell_associator_hom, Cells.cell_associator_inv, one_mul]
  exact hφ

theorem left_monAt (s : D.hom 0 0) : left (S.monAt s) = left (((D.right s).map _ _).obj S.mon) :=
  left_of_arr (S.arr_monAt s)

theorem right_monAt (s : D.hom 0 0) :
    right (S.monAt s) = right (((D.right s).map _ _).obj S.mon) :=
  right_of_arr (S.arr_monAt s)

/-- The action of the monad is associative. -/
theorem cell_act_mul : right S.free (Cells.cell S.mul) * Cells.cell S.split.act =
    left S.mon (Cells.cell S.split.act) * Cells.cell S.split.act := by
  have h := congrArg Cells.cell S.split.act_mul
  simpa only [Cells.cell_comp, Cells.cell_associator_hom, one_mul, ← Cells.left_cell,
    ← Cells.right_cell] using h

/-- Equivariant isomorphisms are whiskered. -/
theorem exists_iso_free {t : D.hom 0 0} {g h : S.obj ⟶ t} (φ : S.free ≫ g ≅ S.free ≫ h)
    (hφ : right g (Cells.cell S.split.act) * Cells.cell φ.hom =
      left S.mon (Cells.cell φ.hom) * right h (Cells.cell S.split.act)) :
    ∃ κ : g ≅ h, S.free ◁ κ.hom = φ.hom := by
  have key {g h : S.obj ⟶ t} (φ : S.free ≫ g ⟶ S.free ≫ h)
      (hφ : right g (Cells.cell S.split.act) * Cells.cell φ =
        left S.mon (Cells.cell φ) * right h (Cells.cell S.split.act)) :
      ∃ κ : g ⟶ h, S.free ◁ κ = φ := S.split.exists_whiskerLeft_eq φ (Cells.cell_injective (by
    simpa only [Cells.cell_comp, Cells.cell_associator_hom, Cells.cell_associator_inv, one_mul,
      ← Cells.left_cell, ← Cells.right_cell] using hφ))
  obtain ⟨κ, hκ⟩ := key φ.hom hφ
  obtain ⟨κ', hκ'⟩ := key φ.inv (((isUnit_cell φ).map (left S.mon)).mul_left_cancel (by
    have e : Cells.cell φ.hom * Cells.cell φ.inv = 1 := by
      rw [← Cells.cell_comp, φ.hom_inv_id, Cells.cell_id]
    rw [← mul_assoc, ← hφ, mul_assoc, e, mul_one, ← mul_assoc, ← map_mul, e, map_one, one_mul]))
  exact ⟨⟨κ, κ', S.split.whiskerLeft_injective (by
    rw [whiskerLeft_comp, hκ, hκ', φ.hom_inv_id, whiskerLeft_id]), S.split.whiskerLeft_injective (by
    rw [whiskerLeft_comp, hκ, hκ', φ.inv_hom_id, whiskerLeft_id])⟩, hκ⟩

/-- The monad passes the free 1-morphism. -/
def freeSwap : S.free ≫ S.monAt S.obj ≅ S.mon ≫ S.free :=
  castIso (D.interchange S.mon S.free).symm
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_monAt]
      exact congrArg (hcomp · _) (leftArr_unit D (arr S.free)))
    (by
      rw [arr_comp_eq, arr_comp_eq]
      exact congrArg₂ hcomp (rightArr_unit D (arr S.mon)) (leftArr_unit D (arr S.free)))

theorem cell_freeSwap : Cells.cell S.freeSwap.hom = Cells.crossInv D S.mon S.free :=
  cell_of_cell (cell_castIso_hom _ _ _)

theorem cell_freeSwap_inv : Cells.cell S.freeSwap.inv = Cells.cross D S.mon S.free :=
  cell_of_cell (cell_castIso_inv _ _ _)

/-- **The monad acts by scalars** on the object through which it splits. -/
theorem exists_scalar : ∃ a : S.monAt S.obj ⟶ 𝟙 S.obj, left S.free (Cells.cell a) =
    Cells.crossInv D S.mon S.free * Cells.cell S.split.act := by
  obtain ⟨a, ha⟩ := S.split.exists_whiskerLeft_eq (f := S.monAt S.obj) (g := 𝟙 S.obj)
    (S.freeSwap.hom ≫ S.split.act ≫ (ρ_ S.free).inv) (Cells.cell_injective (by
      have h₁ := Cells.crossInv_natural_right D S.mon S.split.act
      simp only [Cells.crossInv_comp_right, left_left_unit, right_left_unit, left_right_unit,
        Cells.tensorLeft_unit] at h₁
      simp only [Cells.cell_comp, Cells.cell_associator_hom, Cells.cell_associator_inv, one_mul,
        Cells.cell_rightUnitor_inv, mul_one, ← Cells.left_cell, ← Cells.right_cell, cell_freeSwap,
        map_mul, right_monAt, Cells.right_id_cell]
      rw [← mul_assoc, h₁, mul_assoc, mul_assoc, ← S.cell_act_mul, ← mul_assoc (right S.free _),
        ← map_mul, S.comm, S.cell_act_mul, mul_assoc]))
  refine ⟨a, ?_⟩
  rw [Cells.left_cell, ha, Cells.cell_comp, Cells.cell_comp, cell_freeSwap,
    Cells.cell_rightUnitor_inv, mul_one]

end SplitAlgebra

end FurtherProofs.MultifusionClassification
