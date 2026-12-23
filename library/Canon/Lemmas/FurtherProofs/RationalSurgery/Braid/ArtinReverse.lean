/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FreeGroup.Artin
import Mathlib.Tactic.Group

/-!
# The Artin relators of the reversed braid word

The group presented by the generators `x_0, …, x_{n-1}` and the relators `x_k⁻¹ * w(x_k)` of a
braid word `w` is the group of the closed braid of `w`. Reading the word backwards (the letters
in the opposite order, not inverted) gives an isomorphic group, and the isomorphism carries every
generator to a conjugate of the inverse of the same generator.

The isomorphism is induced by the involution `Braid.prefixFlip` of the free group that maps
`x_p` to `P_p * x_p⁻¹ * P_p⁻¹`, where `P_p = x_0 * ⋯ * x_{p-1}`: it conjugates the automorphism
of a letter to its inverse, hence the automorphism of the reversed word to the inverse of the
automorphism of the word.
-/

namespace FurtherProofs.RationalSurgery.Braid

variable {n : ℕ}

/-- The product `x_0 * ⋯ * x_{k-1}` of the first `k` generators of the free group on
`x_0, …, x_{n-1}`; the product of all of them when `k ≥ n`. -/
def initialProd (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | k + 1 => initialProd n k * if h : k < n then FreeGroup.of ⟨k, h⟩ else 1

/-- The empty product of generators. -/
@[simp]
theorem initialProd_zero : initialProd n 0 = 1 :=
  rfl

/-- The product of the first `k + 1` generators, when there is a generator `x_k`. -/
theorem initialProd_succ_of_lt {k : ℕ} (h : k < n) :
    initialProd n (k + 1) = initialProd n k * FreeGroup.of ⟨k, h⟩ := by
  rw [initialProd, dif_pos h]

/-- The product of the first `k + 1` generators, when there is no generator `x_k`. -/
theorem initialProd_succ_of_le {k : ℕ} (h : n ≤ k) : initialProd n (k + 1) = initialProd n k := by
  rw [initialProd, dif_neg (not_lt.2 h), mul_one]

/-- The product of the generators up to `x_p`. -/
theorem initialProd_succ_val (p : Fin n) :
    initialProd n (p.val + 1) = initialProd n p.val * FreeGroup.of p :=
  initialProd_succ_of_lt p.isLt

/-- The inverse Artin endomorphism of two neighbouring generators `x_a`, `x_{a+1}` fixes the
products `x_0 * ⋯ * x_{k-1}` that contain both of them or none. -/
theorem artinInvHom_initialProd {a b : Fin n} (hb : b.val = a.val + 1) {k : ℕ}
    (hk : k ≤ a.val ∨ a.val + 2 ≤ k) :
    FreeGroup.artinInvHom a b (initialProd n k) = initialProd n k := by
  have hab : a ≠ b := fun h => by simp [h] at hb
  have h1 : ∀ k, k ≤ a.val → FreeGroup.artinInvHom a b (initialProd n k) = initialProd n k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkn : k < n := by have := a.isLt; omega
      rw [initialProd_succ_of_lt hkn, map_mul, ih (by omega),
        FreeGroup.artinInvHom_of_ne (fun h => by simp [← h] at hk)
          (fun h => by simp [← h] at hb; omega)]
  have h2 : FreeGroup.artinInvHom a b (initialProd n (a.val + 2)) = initialProd n (a.val + 2) := by
    have e : initialProd n (a.val + 2) = initialProd n a.val * FreeGroup.of a * FreeGroup.of b := by
      have hbn : a.val + 1 < n := by have := b.isLt; omega
      rw [initialProd_succ_of_lt hbn, initialProd_succ_val]
      congr 2
      exact Fin.ext hb.symm
    rw [e, map_mul, map_mul, h1 _ le_rfl, FreeGroup.artinInvHom_of_left,
      FreeGroup.artinInvHom_of_right hab]
    group
  rcases hk with hk | hk
  · exact h1 k hk
  · induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k hk ih =>
      by_cases hkn : k < n
      · rw [initialProd_succ_of_lt hkn, map_mul, ih,
          FreeGroup.artinInvHom_of_ne (fun h => by simp [← h] at hk)
            (fun h => by simp [← h] at hb; omega)]
      · rw [initialProd_succ_of_le (not_lt.1 hkn), ih]

end FurtherProofs.RationalSurgery.Braid
