import Canon.Lemmas.KazhdanWenzl.TowerHecke
import Canon.Lemmas.KazhdanWenzl.TowerStop

/-!
# The column elements of the Hecke algebras

For a scalar `q` of a field write `[j] = 1 + q + ⋯ + q ^ (j - 1)`. The column elements
`a m` of the Hecke algebras `H_m` with the quadratic relation `(g - q) (g + 1) = 0` are given by
`a 0 = a 1 = 1` and

`a (j + 2) = ([j + 1] / [j + 2]) a (j + 1) (q - g_j) a (j + 1) - (q [j] / [j + 2]) a (j + 1)`,

where `a (j + 1)` is read in `H_(j + 2)` and `g_j` is the last generator. They depend on `q` and
on the number of strands only.

* `HeckeAlgebraB.columnElt`: the column elements.
* `KazhdanWenzl.Tower.Chain.heckeHom_columnElt`: in a tower with a chain of idempotents of
  length `N`, in which the partial traces of `1` and of the idempotent differ, the Hecke
  homomorphism of a scalar `q` with `τ (1 + q) ^ 2 = q` sends the column element on `j` strands
  to the `j`-th idempotent of the chain, for `1 ≤ j ≤ N + 1`. So the idempotents of a chain are
  the images of elements of the Hecke algebras that do not depend on the tower.
-/

universe u v

namespace HeckeAlgebraB

variable {F : Type u} [Field F]

/-- The column element of the Hecke algebra on `m` strands with parameter `q`: `1` for
`m ≤ 1`, and `a (j + 2) = ([j + 1] / [j + 2]) a (j + 1) (q - T_j) a (j + 1) -
(q [j] / [j + 2]) a (j + 1)`, where `[j] = 1 + q + ⋯ + q ^ (j - 1)` and `a (j + 1)` is taken
in the Hecke algebra on `j + 2` strands. If no `[j]` with `j ≤ m` vanishes it is the
`q`-antisymmetriser, the idempotent of the sign representation `T_i ↦ -1`. -/
noncomputable def columnElt (q : F) : ∀ m : ℕ, HeckeAlgebraB F (q - 1) q m
  | 0 => 1
  | 1 => 1
  | j + 2 =>
    ((∑ i ∈ Finset.range (j + 1), q ^ i) / ∑ i ∈ Finset.range (j + 2), q ^ i) •
        (incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1)) *
          (q • 1 - T (q - 1) q (⟨j, by omega⟩ : Fin (j + 2 - 1))) *
          incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1))) -
      ((q * ∑ i ∈ Finset.range j, q ^ i) / ∑ i ∈ Finset.range (j + 2), q ^ i) •
        incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1))

/-- The recursion of the column elements. -/
theorem columnElt_succ_succ (q : F) (j : ℕ) :
    columnElt q (j + 1 + 1) =
      ((∑ i ∈ Finset.range (j + 1), q ^ i) / ∑ i ∈ Finset.range (j + 1 + 1), q ^ i) •
          (incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1)) *
            (q • 1 - T (q - 1) q (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1 + 1 - 1))) *
            incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1))) -
        ((q * ∑ i ∈ Finset.range j, q ^ i) / ∑ i ∈ Finset.range (j + 1 + 1), q ^ i) •
          incl (q - 1) q (Nat.le_succ (j + 1)) (columnElt q (j + 1)) := by
  rw [columnElt]

end HeckeAlgebraB

namespace KazhdanWenzl

namespace Tower.Chain

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]
  {T : Tower F A} {N : ℕ}

/-- **The column elements go to the idempotents of a chain.** In a tower with a chain of length
`N` and with different partial traces of `1` and of the idempotent, the Hecke homomorphism of a
parameter `q` with `τ (1 + q) ^ 2 = q` sends the column element on `j` strands to the idempotent
`z j` of the chain, for `1 ≤ j ≤ N + 1`. -/
theorem heckeHom_columnElt (c : T.Chain N) (hηd : T.η ≠ T.d) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ N + 1) :
    T.heckeHom q hq j (HeckeAlgebraB.columnElt q j) = c.z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [show HeckeAlgebraB.columnElt q (0 + 1) = 1 from rfl, map_one, c.z_one]
    | succ j =>
      have hjN : j < N := by omega
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le j)) (by omega)
      obtain ⟨-, hu', hs⟩ := c.s_mul_geom_sum_of_lt hηd q hq hjN
      have hb : ∑ i ∈ Finset.range (j + 1), q ^ i = q * ∑ i ∈ Finset.range j, q ^ i + 1 :=
        geom_sum_succ
      have hcc : ∑ i ∈ Finset.range (j + 1 + 1), q ^ i =
          q * ∑ i ∈ Finset.range (j + 1), q ^ i + 1 := geom_sum_succ
      have hT : q • (1 : A (j + 1 + 1)) - (q • (1 : A (j + 1 + 1)) - (1 + q) • T.e j) =
          (1 + q) • T.e j := sub_sub_cancel _ _
      rw [HeckeAlgebraB.columnElt_succ_succ, map_sub, map_smul, map_smul, map_mul, map_mul,
        map_sub, map_smul, map_one, T.heckeHom_incl, ih', T.heckeHom_T, T.ePos_last, hT,
        mul_smul_comm, smul_mul_assoc, c.corner j hjN]
      generalize c.s j = s at hs
      generalize ∑ i ∈ Finset.range j, q ^ i = a at hs hb
      generalize ∑ i ∈ Finset.range (j + 1), q ^ i = b at hs hb hcc
      generalize ∑ i ∈ Finset.range (j + 1 + 1), q ^ i = c' at hu' hcc
      have e1 : b / c' * ((1 + q) * s) - q * a / c' = 0 := by
        field_simp
        linear_combination hs
      have e2 : b / c' * ((1 + q) * (1 - s)) = 1 := by
        field_simp
        linear_combination (-1 : F) * hs - hcc + hb
      calc (b / c') • (1 + q) • (s • T.ι (j + 1) (c.z (j + 1)) + (1 - s) • c.z (j + 1 + 1)) -
            (q * a / c') • T.ι (j + 1) (c.z (j + 1))
          = (b / c' * ((1 + q) * s) - q * a / c') • T.ι (j + 1) (c.z (j + 1)) +
              (b / c' * ((1 + q) * (1 - s))) • c.z (j + 1 + 1) := by module
        _ = c.z (j + 1 + 1) := by rw [e1, e2, zero_smul, zero_add, one_smul]

end Tower.Chain

end KazhdanWenzl
