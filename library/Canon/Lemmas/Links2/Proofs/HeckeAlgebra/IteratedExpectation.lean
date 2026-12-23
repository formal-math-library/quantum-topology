/-
The conditional expectations of the Hecke algebras over several strands.
-/
import Canon.Lemmas.LMOV.Congruence.BlockExpectation
import Canon.Published2.HeckeTower.IteratedExpectation

/-!
# Conditional expectations over several strands

The proofs close off the top `k` of `m + k + 1` strands in the Hecke algebra by `topEps`.  This is
the official conditional expectation from `(m + 1) + k` strands to `m + 1` strands, for every ground
ring, all parameters and all numbers of strands.

## Main results

* `Published2.Links.HeckeAlgebra.conditionalExpectation_succ`: one strand.
* `Published2.Links.HeckeAlgebra.topEps_eq_iteratedExpectation`: several strands.
-/

open HeckeAlgebraB LMOV.Congruence

namespace Published2.Links.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- The conditional expectation that takes off one strand is the one of the proofs. -/
theorem conditionalExpectation_succ (z : R) (n : ℕ) :
    HeckeTower.conditionalExpectation a b z (n + 1) = Induced.eps z n := by
  refine (HeckeTower.existsUnique_conditionalExpectation a b z (n + 1)).unique
    (Classical.choose_spec
      (HeckeTower.existsUnique_conditionalExpectation a b z (n + 1)).exists)
    ⟨Induced.eps_up z n, fun x y i hi => ?_⟩
  obtain rfl : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.succ.inj hi)
  rw [← Induced.gen_of_lt (Nat.lt_succ_self n)]
  exact Induced.eps_mid z n x y

/-- **Closing several strands**: the map of the proofs is the official conditional expectation.  The
tower map `incl` writes the number `m + k + 1` of strands as `(m + 1) + k`. -/
theorem topEps_eq_iteratedExpectation (z : R) (m k : ℕ) (u : HeckeAlgebraB R a b (m + k + 1)) :
    topEps z m k u = HeckeTower.iteratedExpectation a b z (m + 1) k
      (incl a b (Nat.add_right_comm m k 1).le u) := by
  induction k with
  | zero => exact (incl_refl_apply a b _ u).symm
  | succ k ih =>
    have key : ∀ {n N : ℕ} (h : n + 1 = N) (u : HeckeAlgebraB R a b (n + 1 + 1)),
        HeckeTower.conditionalExpectation a b z N (incl a b (Nat.succ_le_succ h.le) u) =
          incl a b h.le (Induced.eps z n u) := by
      rintro n _ rfl u
      rw [incl_refl_apply, incl_refl_apply, conditionalExpectation_succ]
    rw [topEps_succ, ih, ← key (Nat.add_right_comm m k 1)]
    rfl

end Published2.Links.HeckeAlgebra
