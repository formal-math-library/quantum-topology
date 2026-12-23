/-
The relation of a surface group in the group of a surface that it covers cyclically.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group

/-!
# The relation of a cyclic covering

Let `a`, `b` and `x j`, `y j` satisfy the relation `⁅a, b⁆ ⁅x 0, y 0⁆ ⋯ = 1` of a closed surface.
Then `a ^ m`, `b` and the conjugates of the other elements by the powers `a ^ k`, for `k < m`,
satisfy the relation of the covering of degree `m`.

## Main results

* `Published2.SurfaceGroup.commutator_pow_mul_prod`: the relation of the covering.
* `Published2.SurfaceGroup.conj_pow_eq`: the conjugates of `b` in terms of these elements.
-/

open scoped commutatorElement

namespace Published2.SurfaceGroup

variable {G : Type*} [Group G] {a b w : G}

/-- The value of the relator at elements of a group, with the first handle apart. -/
theorem lift_relator_succ {n : ℕ} (f : Fin (n + 1) ⊕ Fin (n + 1) → G) :
    FreeGroup.lift f (SurfaceGroup.relator (n + 1)) = ⁅f (.inl 0), f (.inr 0)⁆ *
      (List.ofFn fun i : Fin n => ⁅f (.inl i.succ), f (.inr i.succ)⁆).prod := by
  simp [SurfaceGroup.relator, List.ofFn_succ, map_list_prod, List.map_ofFn, Function.comp_def]

/-- A standard generator of the group of a closed surface. -/
abbrev gen {n : ℕ} (x : Fin n ⊕ Fin n) : SurfaceGroup n := PresentedGroup.of x

/-- The standard generators satisfy the relation, with the first handle apart. -/
theorem relation_succ (n : ℕ) : ⁅gen (n := n + 1) (.inl 0), gen (.inr 0)⁆ *
    (List.ofFn fun i : Fin n => ⁅gen (.inl i.succ), gen (.inr i.succ)⁆).prod = 1 := by
  rw [← lift_relator_succ]
  refine (DFunLike.congr_fun (FreeGroup.ext_hom _ (PresentedGroup.mk _) fun x => ?_) _).trans
    (PresentedGroup.one_of_mem rfl)
  rw [FreeGroup.lift_apply_of]
  rfl

/-- The relation holds for the powers of `a`, if `w` completes the commutator of `a` and `b` to one:
the conjugates of `w` complete the commutator of `a ^ m` and `b` to one. -/
theorem commutator_pow_mul_prod (h : ⁅a, b⁆ * w = 1) (m : ℕ) :
    ⁅a ^ m, b⁆ * (List.ofFn fun k : Fin m => MulAut.conj (a ^ (k : ℕ)) w).prod = 1 := by
  obtain rfl : w = ⁅a, b⁆⁻¹ := eq_inv_of_mul_eq_one_right h
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last]
    rw [eq_inv_of_mul_eq_one_right ih]
    simp only [MulAut.conj_apply, commutatorElement_def]
    group

/-- The conjugate of `b` by `a ^ k`. -/
theorem conj_pow_eq (h : ⁅a, b⁆ * w = 1) (k : ℕ) :
    MulAut.conj (a ^ k) b =
      (List.ofFn fun i : Fin k => MulAut.conj (a ^ (i : ℕ)) w).prod⁻¹ * b := by
  have h' := eq_inv_of_mul_eq_one_left (commutator_pow_mul_prod h k)
  rw [← h', commutatorElement_def, MulAut.conj_apply]
  group

/-- **The relation of the covering**, handle by handle. -/
theorem relation_cyclic {g : ℕ} (x y : Fin g → G)
    (h : ⁅a, b⁆ * (List.ofFn fun j => ⁅x j, y j⁆).prod = 1) (m : ℕ) :
    ⁅a ^ m, b⁆ * (List.ofFn fun i : Fin (m * g) =>
      ⁅MulAut.conj (a ^ (i.divNat : ℕ)) (x i.modNat),
        MulAut.conj (a ^ (i.divNat : ℕ)) (y i.modNat)⁆).prod = 1 := by
  rw [← commutator_pow_mul_prod h m, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 3
  funext k
  rw [map_list_prod, List.map_ofFn, Function.comp_apply]
  congr 2
  funext j
  have hk : ((k : ℕ) * g + j) / g = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ (j.pos), Nat.div_eq_of_lt j.2, zero_add]
  have hj : ((k : ℕ) * g + j) % g = j := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.2]
  simp only [Fin.divNat, Fin.modNat, hk, hj, Fin.eta, Function.comp_apply, map_commutatorElement]

end Published2.SurfaceGroup
