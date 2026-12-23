import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoops
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic

/-!
# Columns and rows of the configurations of a bicharacter

The configurations of the zero bicharacter with one column and two rows are more than those with
two columns and one row, so the two indices of a grid cannot be exchanged.

## Main results

* `HigherFusion.BicharacterLoops.isEmpty_iso_columns_rows`: the classification diagrams of the two
  groupoids of configurations are not isomorphic.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bicharacter

namespace HigherFusion.BicharacterLoops

variable {B : Type u} [AddCommGroup B]

/-- The function on pairs of three vertices with three given values. -/
def pairValues (v : B × B × B) (i j : Fin 3) : B :=
  if i = 0 ∧ j = 1 then v.1 else if i = 0 ∧ j = 2 then v.2.1 else
    if i = 1 ∧ j = 2 then v.2.2 else 0

/-- The configuration with one column and two rows of three given values. -/
def rowGrid (v : B × B × B) : Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) ⦋1⦌ ⦋2⦌ :=
  ⟨Config.ofPotential ![1, Twisted.coboundary (pairValues v)] fun p i => by
    fin_cases p <;> fin_cases i <;> simp [pairValues], Config.φ_self _⟩

theorem rowGrid_injective : Function.Injective (rowGrid (B := B)) := fun v w h => by
  have e : ∀ i j, ((rowGrid v).obj.g 0 1).φ i j i = ((rowGrid w).obj.g 0 1).φ i j i :=
    fun i j => by rw [h]
  have h₁ := e 0 1
  have h₂ := e 0 2
  have h₃ := e 1 2
  simp [rowGrid, pairValues] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- A normalised cocycle on two vertices is determined by one value. -/
theorem twisted_ext {a b : Twisted (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) (Fin 2)}
    (ha : ∀ i, a.φ i i i = 0) (hb : ∀ i, b.φ i i i = 0) (h : a.φ 0 1 0 = b.φ 0 1 0) : a = b := by
  have key : ∀ z : Twisted (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) (Fin 2),
      (∀ i, z.φ i i i = 0) → ∀ i j k, z.φ i j k = if i = k ∧ i ≠ j then z.φ 0 1 0 else 0 := by
    intro z hz i j k
    have h₁ : z.φ 0 0 1 = 0 := by simpa [hz] using (z.cocycle 0 0 0 1).symm
    have h₂ : z.φ 0 1 1 = 0 := by simpa [hz] using z.cocycle 0 1 1 1
    have h₃ : z.φ 1 1 0 = 0 := by simpa [hz] using (z.cocycle 1 1 1 0).symm
    have h₄ : z.φ 1 0 0 = 0 := by simpa [hz] using z.cocycle 1 0 0 0
    have h₅ : z.φ 1 0 1 = z.φ 0 1 0 := by simpa [h₁, h₂] using (z.cocycle 0 1 0 1).symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h₁, h₂, h₃, h₄, h₅, hz]
  refine Twisted.ext (Subsingleton.elim _ _) ?_
  funext i j k
  rw [key a ha, key b hb, h]

/-- The values that determine a configuration with two columns and one row. -/
def columnValues (s : Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) ⦋2⦌ ⦋1⦌) : B × B :=
  ((s.obj.g 0 1).φ 0 1 0, (s.obj.g 1 2).φ 0 1 0)

theorem columnValues_injective : Function.Injective (columnValues (B := B)) := fun s t h => by
  have h₁ : s.obj.g 0 1 = t.obj.g 0 1 :=
    twisted_ext (s.obj.φ_self _ _) (t.obj.φ_self _ _) (congrArg Prod.fst h)
  have h₂ : s.obj.g 1 2 = t.obj.g 1 2 :=
    twisted_ext (s.obj.φ_self _ _) (t.obj.φ_self _ _) (congrArg Prod.snd h)
  refine ObjectProperty.FullSubcategory.ext (Config.ext ?_)
  refine s.obj.isPairFun.ext_of_root t.obj.isPairFun 0 fun p => ?_
  fin_cases p
  · exact (s.obj.isPairFun.apply_self 0).trans (t.obj.isPairFun.apply_self 0).symm
  · exact h₁
  · exact ((s.obj.isPairFun 0 1 2).symm.trans (by rw [h₁, h₂])).trans (t.obj.isPairFun 0 1 2)

/-- **Columns are not rows.**  For the zero bicharacter with values in the group of two elements
the configurations with one column and two rows and those with two columns and one row have
classification diagrams that are not isomorphic. -/
theorem isEmpty_iso_columns_rows :
    IsEmpty (ofSimplicial.obj (isoNerve
        (Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ ULift.{u} (ZMod 2)) ⦋1⦌ ⦋2⦌)) ≅
      ofSimplicial.obj (isoNerve
        (Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ ULift.{u} (ZMod 2)) ⦋2⦌ ⦋1⦌))) := by
  refine ⟨fun e => ?_⟩
  let B := ULift.{u} (ZMod 2)
  let f : (ofSimplicial.obj (isoNerve
        (Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) ⦋1⦌ ⦋2⦌))).Obj ≃
      (ofSimplicial.obj (isoNerve
        (Grid (0 : PUnit.{u + 1} →+ PUnit.{u + 1} →+ B) ⦋2⦌ ⦋1⦌))).Obj :=
    ((e.app (op (zeroIndex 1))).app (op ⦋0⦌)).toEquiv
  have hf : Function.Injective fun v : B × B × B =>
      columnValues (isoNerveObj (f (isoNervePoint (rowGrid v)))) := fun v w h => by
    have h₁ := columnValues_injective h
    have h₂ := f.injective ((isoNervePoint_isoNerveObj _).symm.trans
      ((congrArg isoNervePoint h₁).trans (isoNervePoint_isoNerveObj _)))
    exact rowGrid_injective (congrArg isoNerveObj h₂)
  have := Fintype.card_le_of_injective _ hf
  simp [B] at this

end HigherFusion.BicharacterLoops
