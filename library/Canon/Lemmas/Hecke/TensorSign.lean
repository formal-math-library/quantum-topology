/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hecke.TensorRep
import Mathlib.Combinatorics.Pigeonhole

/-!
# No sign vectors on more strands than letters

In the tensor-space representation of the Hecke algebra on words in `n` letters, all of them of
the symmetric kind (the exchange operator multiplies a pair of equal letters by `q`), a vector on
which the exchange operators at the first `n` pairs of neighbouring positions all act by `-1` is
zero (`HeckeAlgebraB.TensorRep.eq_zero_of_op_eq_neg`).  The `n + 1` positions involved carry two
equal letters; the coefficient of a word vanishes when two neighbouring positions carry equal
letters, and it vanishes together with the coefficient of the word with two neighbouring letters
exchanged.

This is the reason why the quantum antisymmetriser on `n + 1` strands acts by zero on tensor
powers of an `n`-dimensional space.
-/

namespace HeckeAlgebraB

namespace TensorRep

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {I : Type*} [LinearOrder I] {m : ℕ}

/-- If an exchange operator acts by `-1` on a vector, the coefficient of a word with equal
letters at the two positions vanishes. -/
theorem apply_eq_zero_of_op_eq_neg_of_eq {q s : R} (hq1 : 1 + q ≠ 0) {u v : Fin m}
    {y : (Fin m → I) →₀ R} (hy : op q s (fun _ => q) u v y = -y) {f : Fin m → I}
    (hf : f u = f v) : y f = 0 := by
  have h := congrArg (fun z : (Fin m → I) →₀ R => z f) hy
  simp only [op_apply, hf, alpha_self, beta_self, zero_mul, add_zero, Finsupp.neg_apply] at h
  have h' : (1 + q) * y f = 0 := by linear_combination h
  exact (mul_eq_zero.1 h').resolve_left hq1

/-- If an exchange operator acts by `-1` on a vector, the coefficient of a word vanishes as soon
as the coefficient of the word with the two letters exchanged does. -/
theorem apply_eq_zero_of_op_eq_neg_of_swap {q s : R} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {u v : Fin m} {y : (Fin m → I) →₀ R} (hy : op q s (fun _ => q) u v y = -y) {f : Fin m → I}
    (hf : y (f ∘ Equiv.swap u v) = 0) : y f = 0 := by
  have h := congrArg (fun z : (Fin m → I) →₀ R => z f) hy
  simp only [op_apply, hf, mul_zero, add_zero, Finsupp.neg_apply] at h
  rcases lt_trichotomy (f u) (f v) with h1 | h1 | h1
  · rw [alpha_of_lt _ _ h1, zero_mul] at h
    exact neg_eq_zero.1 h.symm
  · exact apply_eq_zero_of_op_eq_neg_of_eq hq1 hy h1
  · rw [alpha_of_gt _ _ h1] at h
    have h' : q * y f = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left hq

/-- **No sign vectors.**  On words of length `m` in at most `n` letters, `n < m`, a vector on
which the exchange operators of the first `n` pairs of neighbouring positions act by `-1` is
zero. -/
theorem eq_zero_of_op_eq_neg [Fintype I] {q s : R} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) {n : ℕ}
    (hcard : Fintype.card I ≤ n) (hmn : n < m) (y : (Fin m → I) →₀ R)
    (hy : ∀ i : Fin (m - 1), i.val < n → op q s (fun _ => q) (posL i) (posR i) y = -y) :
    y = 0 := by
  -- two positions `a < b ≤ n` with equal letters, by induction on `b - a`
  have key : ∀ d a b : ℕ, ∀ (hb : b < m) (hab : a < b), b ≤ n → b = a + 1 + d →
      ∀ f : Fin m → I, f ⟨a, by omega⟩ = f ⟨b, hb⟩ → y f = 0 := by
    intro d
    induction d with
    | zero =>
      intro a b hb hab hbn hd f hf
      have ha : a < m - 1 := by omega
      have h1 : (posL (⟨a, ha⟩ : Fin (m - 1)) : Fin m) = ⟨a, by omega⟩ := rfl
      have h2 : (posR (⟨a, ha⟩ : Fin (m - 1)) : Fin m) = ⟨b, hb⟩ := by
        simp [posR, hd]
      refine apply_eq_zero_of_op_eq_neg_of_eq hq1 (hy ⟨a, ha⟩ (by simp; omega)) ?_
      rw [h1, h2]
      exact hf
    | succ d ih =>
      intro a b hb hab hbn hd f hf
      have hb1 : b - 1 < m - 1 := by omega
      have h1 : (posL (⟨b - 1, hb1⟩ : Fin (m - 1)) : Fin m) = ⟨b - 1, by omega⟩ := rfl
      have h2 : (posR (⟨b - 1, hb1⟩ : Fin (m - 1)) : Fin m) = ⟨b, hb⟩ := by
        simp only [posR, Fin.ext_iff]
        omega
      refine apply_eq_zero_of_op_eq_neg_of_swap hq hq1 (hy ⟨b - 1, hb1⟩ (by simp; omega)) ?_
      rw [h1, h2]
      refine ih a (b - 1) (by omega) (by omega) (by omega) (by omega) _ ?_
      have ha1 : (⟨a, by omega⟩ : Fin m) ≠ ⟨b - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      have ha2 : (⟨a, by omega⟩ : Fin m) ≠ ⟨b, hb⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha1 ha2,
        Equiv.swap_apply_left]
      exact hf
  ext f
  rw [Finsupp.zero_apply]
  -- pigeonhole on the first `n + 1` positions
  have hlt : Fintype.card I < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => f (Fin.castLE hmn i)) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key (b.val - a.val - 1) a.val b.val (by omega) h (by omega) (by omega) f hfab
  · exact key (a.val - b.val - 1) b.val a.val (by omega) h (by omega) (by omega) f hfab.symm

end TensorRep

end HeckeAlgebraB
