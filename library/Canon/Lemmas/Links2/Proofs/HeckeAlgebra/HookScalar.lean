import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.LMOV.Congruence.PowerSum
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings
import Canon.Published2.YoungDiagram.HookScalar
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Hook scalars and quantum factorials at the parameter `s²`

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa computes with quantum
integers `1 + q + ⋯ + q ^ (n - 1)` at `q = s²`.  Its scalar of a Young diagram is the official
scalar of the quasi-idempotent at `s`, which is made from balanced quantum integers, and its
quantum factorials are the official ones at `s²`.  Both hold for every unit `s` of a commutative
ring.

## Main results

* `Published2.Links.HookScalar.hookScalar_eq`: the scalars of the Young diagrams.
* `Published2.Links.HookScalar.qfac_eq`: the quantum factorials.
-/

open Finset LMOV.Congruence

namespace Published2.Links.HookScalar

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The product of powers of a unit. -/
theorem prod_zpow {ι : Type*} (S : Finset ι) (a : ι → ℤ) :
    ∏ c ∈ S, ((s ^ a c : Rˣ) : R) = ((s ^ ∑ c ∈ S, a c : Rˣ) : R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [prod_insert hc, sum_insert hc, ih, zpow_add, Units.val_mul]

/-- **The scalar of a Young diagram** in the integrality proof, a power of `s²` times the product of
the quantum hook lengths at `s²`, is the official scalar at `s`. -/
theorem hookScalar_eq (μ : YoungDiagram) :
    hookScalar s μ = Published2.YoungDiagram.hookScalar s μ := by
  have h : ∀ c ∈ μ.cells,
      ((s ^ ((c.2 : ℤ) - c.1) : Rˣ) : R) * QuantumGroup.qInt s (μ.hookLength c) =
      ((s ^ ((c.2 : ℤ) - c.1 - ((μ.hookLength c : ℤ) - 1)) : Rˣ) : R) *
        HeckeAlgebraB.ContentRep.qnum (s ^ 2) (μ.hookLength c) := fun c hc => by
    have hpos := hookLength_pos hc
    rw [← HeckeCrossing.bundleNum_eq, bundleNum, ← mul_assoc, ← Units.val_mul]
    congr 2
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1
    omega
  rw [Published2.YoungDiagram.hookScalar, prod_congr rfl h, prod_mul_distrib, prod_zpow, hookScalar,
    sum_sub_distrib, μ.sum_hookLength_sub_one, ← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul,
    ← zpow_natCast, ← zpow_neg, ← sum_sub_distrib]
  congr 3
  rw [Nat.cast_mul, Nat.cast_sum, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by push_cast; ring

/-- The quantum integer of a natural number is the official one, for every unit. -/
theorem qnum_natCast_eq (t : Rˣ) (n : ℕ) : HeckeAlgebraB.ContentRep.qnum t n = qInt t n := by
  simp [HeckeAlgebraB.ContentRep.qnum_natCast, qInt]

/-- **The quantum factorial** `[1] [2] ⋯ [k]` of the integrality proof is the official one at
`s²`. -/
theorem qfac_eq (k : ℕ) : qfac s k = qFactorial (s ^ 2) k :=
  prod_congr rfl fun i _ =>
    (qnum_natCast_eq (s ^ 2) (i + 1)).trans (congrArg (qInt (s ^ 2)) (Nat.cast_succ i))

end Published2.Links.HookScalar
