/-
The classes on the Deligne–Mumford spaces in Mumford's formula for the Hodge bundle.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# Mumford's classes

Mumford's formula writes the Chern characters of odd degree of the Hodge bundle as multiples of
`T_k = κ_k - ∑ ψ_i^k + ½ ι_* ∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b`, where `ι` is the gluing of a node and
`ψ'`, `ψ''` are the cotangent line classes at its two branches.

## Main definitions

* `GromovWitten.branchSum k x y`: the sum `∑_{a+b=k-1} (-1)^a x^a y^b`.
* `GromovWitten.mumfordNode M k g n`: its push-forward `½ ι_* ∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b`.
* `GromovWitten.mumfordClass M k g n`: the class `T_k` on `M̄_{g,n}`.

## Main results

* `GromovWitten.branchSum_mul_add`: for odd `k` this sum times `x + y` is `x^k + y^k`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace GromovWitten

section Algebra

variable {R S : Type*} [Ring R] [Ring S] {k : ℕ} {x y : R}

/-- The sum `∑_{a+b=k-1} (-1)^a x^a y^b`. -/
def branchSum (k : ℕ) (x y : R) : R :=
  ∑ a ∈ range k, (-x) ^ a * y ^ (k - 1 - a)

/-- Homomorphisms respect the sum. -/
theorem map_branchSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (k : ℕ) (x y : R) :
    f (branchSum k x y) = branchSum k (f x) (f y) := by
  simp [branchSum]

/-- For odd `k` the sum times `x + y` is `x^k + y^k`. -/
theorem branchSum_mul_add (hk : Odd k) (h : Commute x y) :
    branchSum k x y * (x + y) = x ^ k + y ^ k := by
  have := h.neg_left.geom_sum₂_mul k
  rw [hk.neg_pow, ← neg_add', ← neg_add', mul_neg, neg_inj] at this
  exact this

/-- For odd `k` the sum is symmetric. -/
theorem branchSum_comm (hk : Odd k) (h : Commute x y) : branchSum k y x = branchSum k x y := by
  rw [branchSum, branchSum, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  rw [show k - 1 - (k - 1 - a) = a by omega, ((h.symm.neg_left).pow_pow _ _).eq,
    neg_pow x, neg_pow y, ← mul_assoc, ((Commute.neg_one_left (x ^ a)).pow_left a).eq,
    neg_one_pow_congr (m := a) (n := k - 1 - a) (by
      obtain ⟨l, rfl⟩ := hk
      rw [Nat.even_iff, Nat.even_iff]
      omega)]

end Algebra

variable (M : ModuliIntersectionData.{1})

/-- The class `∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b` at a separating node. -/
def sepBranchSum (k g₁ n₁ g₂ n₂ : ℕ) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  branchSum k (pullFst (M.psiClass (Fin.last n₁))) (pullSnd (M.psiClass (Fin.last n₂)))

/-- The class `∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b` at a non-separating node. -/
def loopBranchSum (k g n : ℕ) : ComplexCohomology (M.space g (n + 2)) :=
  branchSum k (M.psiClass (Fin.last n).castSucc) (M.psiClass (Fin.last (n + 1)))

/-- The part of Mumford's class carried by the curves with a node:
`½ ι_* ∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b`. -/
def mumfordNode (k g n : ℕ) : ComplexCohomology (M.space g n) :=
  boundaryPush M g n
    (fun s => sepBranchSum M k s.genusFst s.legs.card s.genusSnd s.legsᶜ.card)
    fun x => loopBranchSum M k x.1 n

/-- **Mumford's class** `T_k = κ_k - ∑ ψ_i^k + ½ ι_* ∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b`. -/
def mumfordClass (k g n : ℕ) : ComplexCohomology (M.space g n) :=
  kappaClass M k g n - ∑ i, M.psiClass i ^ k + mumfordNode M k g n

end GromovWitten
