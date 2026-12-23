import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.LMO.Trees
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Units of the truncated algebra of trivalent graphs

In the algebra `A(∅)/D_{>n}` of trivalent graphs modulo those with more than `2n` trivalent
vertices, over a field, a graph with vertices is nilpotent: a product of more than `2n` graphs
with vertices has more than `2n` vertices. Hence the class of `c + m`, for a scalar `c` and a
combination `m` of graphs with vertices, is invertible exactly when `c` is not zero.

## Main results

* `Jacobi.Space.Truncated.isNilpotent_mk_of_mem`: the class of an element of a part with at
  least one trivalent vertex is nilpotent.
* `Jacobi.Space.Truncated.one_ne_zero`: the truncated algebra is not the zero ring.
* `Jacobi.Space.Truncated.isUnit_mk_smul_one_add_iff`: the class of `c + m` is invertible
  exactly when `c ≠ 0`.
-/

noncomputable section

namespace Jacobi.Space

variable (K : Type*) [Field K]

/-- In the truncation `A(∅)/D_{>n}` the class of an element of a part with at least one
trivalent vertex is nilpotent. -/
theorem Truncated.isNilpotent_mk_of_mem (n : ℕ) {j : ℕ} (hj : 0 < j) {x : Space K Empty}
    (hx : x ∈ trivalentPart K Empty j) : IsNilpotent (Truncated.mk K n x) := by
  refine ⟨2 * n + 1, ?_⟩
  rw [← map_pow]
  have hpow : ∀ e : ℕ, x ^ e ∈ trivalentPart K Empty (e * j) := by
    intro e
    induction e with
    | zero =>
      rw [pow_zero, Nat.zero_mul]
      exact one_mem_trivalentPart K
    | succ e ih =>
      rw [pow_succ, Nat.succ_mul]
      exact mul_mem_trivalentPart K ih hx
  refine Truncated.mk_eq_zero_of_mem K ?_ (hpow (2 * n + 1))
  calc 2 * n < (2 * n + 1) * 1 := by omega
    _ ≤ (2 * n + 1) * j := Nat.mul_le_mul_left _ hj

/-- In the truncation `A(∅)/D_{>n}` the class of a combination of graphs with trivalent
vertices is nilpotent. -/
theorem Truncated.isNilpotent_mk_of_mem_iSup (n : ℕ) {m : Space K Empty}
    (hm : m ∈ ⨆ j : ℕ, trivalentPart K Empty (j + 1)) : IsNilpotent (Truncated.mk K n m) := by
  induction hm using Submodule.iSup_induction' with
  | mem j x hx => exact Truncated.isNilpotent_mk_of_mem K n (Nat.succ_pos j) hx
  | zero =>
    rw [map_zero]
    exact IsNilpotent.zero
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Commute.isNilpotent_add (Commute.all _ _) hx hy

/-- The truncation `A(∅)/D_{>n}` over a field is not the zero ring: the empty graph is not
zero in it. -/
theorem Truncated.one_ne_zero (n : ℕ) : (1 : Truncated K n) ≠ 0 := by
  intro h
  have h1 : Truncated.mk K n 1 = 0 := by rw [map_one, h]
  have h2 := (Truncated.mk_eq_zero_iff K n 1).1 h1 0 (Nat.zero_le _)
  rw [vertexProj_of_mem K 0 (one_mem_trivalentPart K)] at h2
  have h3 := LMO.aug_one K
  rw [h2, map_zero] at h3
  exact zero_ne_one h3

/-- In the truncation `A(∅)/D_{>n}` over a field, the class of `c + m`, for a scalar `c` and a
combination `m` of graphs with trivalent vertices, is invertible exactly when `c` is not
zero. -/
theorem Truncated.isUnit_mk_smul_one_add_iff (n : ℕ) (c : K) {m : Space K Empty}
    (hm : m ∈ ⨆ j : ℕ, trivalentPart K Empty (j + 1)) :
    IsUnit (Truncated.mk K n (c • 1 + m)) ↔ c ≠ 0 := by
  have hnil := Truncated.isNilpotent_mk_of_mem_iSup K n hm
  have : Nontrivial (Truncated K n) := ⟨⟨1, 0, Truncated.one_ne_zero K n⟩⟩
  rw [map_add, map_smul, map_one]
  constructor
  · rintro hu rfl
    rw [zero_smul, zero_add] at hu
    exact hnil.not_isUnit hu
  · intro hc
    have hu : IsUnit (c • (1 : Truncated K n)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 c hc).map (algebraMap K (Truncated K n))
    exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)

end Jacobi.Space
