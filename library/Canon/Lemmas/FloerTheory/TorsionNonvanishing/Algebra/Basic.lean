/-
Definitions and first lemmas: the algebra of winding one more circle.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The algebra of winding one more circle: definitions and first lemmas

## Main definitions

* `FloerTheory.TorsionNonvanishing.IsExact`: every cycle is a boundary.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses`: the homology has exactly two elements.
* `FloerTheory.TorsionNonvanishing.cone`: the cone of a chain map.
* `FloerTheory.TorsionNonvanishing.Tower`, `atOne`, `towerUnit`: iterated power series, the
  reduction at `u = 1`, and the units `u = 1 + X`.
-/

open Matrix Module

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {A : Type*} [CommRing A] {G G' : Type*} [Fintype G] [Fintype G']

/-- A finite complex is exact: every cycle is a boundary. -/
def IsExact (D : Matrix G G A) : Prop :=
  ∀ z, D *ᵥ z = 0 → ∃ w, D *ᵥ w = z

/-- The homology of a finite complex in characteristic two has exactly two elements. -/
def HasTwoClasses (D : Matrix G G A) : Prop :=
  ∃ c, D *ᵥ c = 0 ∧ (∀ w, D *ᵥ w ≠ c) ∧
    ∀ z, D *ᵥ z = 0 → (∃ w, D *ᵥ w = z) ∨ ∃ w, D *ᵥ w = z + c

/-- The cone of a chain map. -/
def cone (D : Matrix G G A) (D' : Matrix G' G' A) (v : Matrix G' G A) :
    Matrix (G ⊕ G') (G ⊕ G') A :=
  fromBlocks D 0 v D'

theorem cone_mulVec (D : Matrix G G A) (D' : Matrix G' G' A) (v : Matrix G' G A) (x : G → A)
    (y : G' → A) : cone D D' v *ᵥ Sum.elim x y = Sum.elim (D *ᵥ x) (v *ᵥ x + D' *ᵥ y) := by
  rw [cone, fromBlocks_mulVec]
  simp

section Tower

/-- Iterated power series over the field of two elements. -/
def Tower : ℕ → Type
  | 0 => ZMod 2
  | n + 1 => PowerSeries (Tower n)

instance instCommRingTower : ∀ n, CommRing (Tower n)
  | 0 => inferInstanceAs (CommRing (ZMod 2))
  | n + 1 => haveI := instCommRingTower n; inferInstanceAs (CommRing (PowerSeries (Tower n)))

/-- All variables set to zero, so all units to one. -/
def atOne : ∀ n, Tower n →+* ZMod 2
  | 0 => RingHom.id (ZMod 2)
  | n + 1 => (atOne n).comp (PowerSeries.constantCoeff (R := Tower n))

/-- The constants of one more variable. -/
def towerC (n : ℕ) : Tower n →+* Tower (n + 1) :=
  PowerSeries.C (R := Tower n)

/-- The new variable. -/
def towerVar (n : ℕ) : Tower (n + 1) :=
  PowerSeries.X (R := Tower n)

theorem isUnit_one_add_towerVar (n : ℕ) : IsUnit (1 + towerVar n) :=
  have h : IsUnit (1 + PowerSeries.X : PowerSeries (Tower n)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  h

/-- The units `u = 1 + X`, one for each variable. -/
def towerUnit : ∀ n, Fin n → (Tower n)ˣ
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (isUnit_one_add_towerVar n).unit
      fun i => Units.map (towerC n : Tower n →* Tower (n + 1)) (towerUnit n i)

theorem atOne_towerC (n : ℕ) (a : Tower n) : atOne (n + 1) (towerC n a) = atOne n a :=
  congrArg (atOne n) (PowerSeries.constantCoeff_C a)

theorem atOne_towerVar (n : ℕ) : atOne (n + 1) (towerVar n) = 0 :=
  (congrArg (atOne n) (PowerSeries.constantCoeff_X (R := Tower n))).trans (map_zero _)

theorem towerUnit_last (n : ℕ) :
    (towerUnit (n + 1) (Fin.last n) : Tower (n + 1)) = 1 + towerVar n := by
  simp only [towerUnit, Fin.lastCases_last, IsUnit.unit_spec]

theorem towerUnit_castSucc (n : ℕ) (i : Fin n) :
    (towerUnit (n + 1) i.castSucc : Tower (n + 1)) = towerC n (towerUnit n i) := by
  simp only [towerUnit, Fin.lastCases_castSucc]
  rfl

theorem atOne_towerUnit : ∀ (n : ℕ) (i : Fin n), atOne n (towerUnit n i) = 1
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last => rw [towerUnit_last, map_add, map_one, atOne_towerVar, add_zero]
    | cast i => rw [towerUnit_castSucc, atOne_towerC, atOne_towerUnit n i]

end Tower

end FloerTheory.TorsionNonvanishing
