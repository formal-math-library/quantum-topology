import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.ContainingIntervals
import Canon.Lemmas.HigherFusion.Ribbon.ParameterFamilies
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Cones on simplices of parameters

The cone on a simplex has a new first vertex, the apex.  A family of simplices over the cone joins
its value at the apex to its restriction to the base, and it is pushed to the base by moving the apex
to the first vertex of the base.

## Main definitions

* `AdditionalLemmas.coneParam`: the cone on the parameters of cells, functorial in their operators.
* `AdditionalLemmas.coneBase l`, `AdditionalLemmas.coneRetract l`: the inclusion of the base in the cone on
  `Δ[l]` and the retraction to it.
* `AdditionalLemmas.pushFamily σ e`: the family `σ` over a cone, pushed to the base where `e` is one.
-/

open CategoryTheory Simplicial Opposite HigherFusion

universe u

namespace AdditionalLemmas

/-- The inclusion of the base in the cone on a simplex. -/
def coneBase (l : ℕ) : Fin (l + 1) →o Fin (l + 2) :=
  (Fin.succOrderEmb (l + 1)).toOrderHom

/-- The cone on the parameters of a cell: their simplex with a new first vertex, the apex. -/
def coneParam : BoxCell ⥤ SimplexCategory where
  obj J := ⦋J.cell.dim + 1⦌
  map e := SSet.Augmented.StandardSimplex.shift (SimplexCategory.mkHom ((coneBase _).comp e.1.1))
  map_id J := by
    ext i
    cases i using Fin.cases <;> rfl
  map_comp e e' := by
    ext i
    cases i using Fin.cases <;> rfl

/-- The retraction of the cone on a simplex to its base: the apex goes to the first vertex. -/
def coneRetract (l : ℕ) : Fin (l + 2) →o Fin (l + 1) :=
  ⟨Fin.cases 0 id, fun i j h => by
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos _))
      | succ j => exact Fin.succ_le_succ_iff.1 h⟩

variable {p l n : ℕ}

/-- The parameters of a cone, pushed off the apex where a label is one. -/
def pushBase (θ : Fin (p + 1) →o Fin (l + 2)) (e : Fin (p + 1) →o Fin 2) :
    Fin (p + 1) →o Fin (l + 2) where
  toFun j := max (θ j) (Fin.castLE (Nat.le_add_left 2 l) (e j))
  monotone' _ _ h := max_le_max (θ.monotone h) (e.monotone h)

/-- Parameters in the base stay where they are. -/
theorem pushBase_coneBase (θ : Fin (p + 1) →o Fin (l + 1)) (e : Fin (p + 1) →o Fin 2) :
    pushBase ((coneBase l).comp θ) e = (coneBase l).comp θ :=
  OrderHom.ext _ _ (funext fun j => max_eq_left (Fin.le_def.2 (by
    have := (e j).isLt
    change (e j : ℕ) ≤ (θ j : ℕ) + 1
    omega)))

/-- Where all labels are zero the parameters stay where they are. -/
theorem pushBase_zero (θ : Fin (p + 1) →o Fin (l + 2)) : pushBase θ (OrderHom.const _ 0) = θ :=
  OrderHom.ext _ _ (funext fun _ => max_eq_left (Fin.zero_le _))

/-- Where all labels are one the parameters are retracted to the base. -/
theorem pushBase_one (θ : Fin (p + 1) →o Fin (l + 2)) :
    pushBase θ (OrderHom.const _ 1) = (coneBase l).comp ((coneRetract l).comp θ) :=
  OrderHom.ext _ _ (funext fun j => by
    change max (θ j) 1 = (coneRetract l (θ j)).succ
    cases θ j using Fin.cases with
    | zero => rfl
    | succ i => exact max_eq_left (Fin.le_def.2 (Nat.le_add_left 1 _)))

/-- A family over a cone, pushed to the base where a label is one. -/
def pushFamily {X : SSet.{u}} (σ : ParameterFamily X (l + 1) n) (e : Fin (n + 1) →o Fin 2) :
    ParameterFamily X (l + 1) n :=
  ⟨fun p θ η => σ.1 p (pushBase θ (e.comp η)) η, fun p q α θ η =>
    σ.2 p q α (pushBase θ (e.comp η)) η⟩

end AdditionalLemmas
