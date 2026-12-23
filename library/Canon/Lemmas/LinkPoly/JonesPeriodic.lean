/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinkPoly.JonesSkein
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The Jones polynomial of a periodic code modulo `(p, t ^ p - 1)`

A code with a symmetry of prime order `p` which moves every crossing, keeps the signs and keeps
the numbers of circles of the states: modulo `p` only the symmetric states count, and at `t ^ p = 1`
the contribution of a symmetric state does not see the inversion of `t`.

## Main results

* `Finset.sum_eq_sum_fixed`: an invariant sum modulo `p` is the sum over the fixed points.
* `LinkPoly.jonesAt_inv_eq_of_perm`: the congruence in a ring with `p = 0` and `x ^ (2 p) = 1`.
* `LinkPoly.jones_sub_invert_mem_of_perm`: the congruence for the polynomial.
-/

open Finset

/-- Modulo a prime `p`, the sum of an invariant function over a finite type with a permutation of
order dividing `p` is the sum over the fixed points. -/
theorem Finset.sum_eq_sum_fixed {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] {p : ℕ}
    [hp : Fact p.Prime] (hR : (p : R) = 0) {σ : Equiv.Perm α} (hσ : σ ^ p = 1) (f : α → R)
    (hf : ∀ a, f (σ a) = f a) : ∑ a, f a = ∑ a with σ a = a, f a := by
  classical
  have key : ∀ v : R, ((Finset.card {a | f a = v} : ℕ) : R) =
      (Finset.card {a | f a = v ∧ σ a = a} : ℕ) := by
    intro v
    set τ : Equiv.Perm {a // f a = v} := σ.subtypePerm fun a => by rw [hf]
    have hτ : τ ^ p ^ 1 = 1 := by
      rw [pow_one, Equiv.Perm.subtypePerm_pow]
      ext a
      simp [hσ]
    have h := Equiv.Perm.card_compl_support_modEq hτ
    have e1 : Fintype.card {a // f a = v} = Finset.card {a | f a = v} := Fintype.card_subtype _
    have e2 : τ.supportᶜ.card = Finset.card {a | f a = v ∧ σ a = a} := by
      refine card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ h => Subtype.ext h)
        fun b hb => ?_
      · simp only [mem_compl, Equiv.Perm.notMem_support] at ha
        simpa using ⟨a.2, congrArg Subtype.val ha⟩
      · simp only [mem_filter, mem_univ, true_and] at hb
        exact ⟨⟨b, hb.1⟩, by simpa [Subtype.ext_iff, τ] using hb.2, rfl⟩
    rw [e1, e2] at h
    rw [← Nat.mod_add_div (Finset.card {a | f a = v}) p,
      ← Nat.mod_add_div (Finset.card {a | f a = v ∧ σ a = a}) p, ← h]
    simp [hR]
  have step : ∀ P : α → Prop, ∀ [DecidablePred P],
      ∑ a with P a, f a = ∑ v ∈ univ.image f, (Finset.card {a | f a = v ∧ P a} : ℕ) • v := by
    intro P _
    rw [← sum_fiberwise_of_maps_to (g := f) fun a _ => mem_image_of_mem f (mem_univ a)]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_filter, sum_congr rfl fun a ha => (mem_filter.1 ha).2.2, sum_const]
    exact congrArg (· • v) (congrArg card (filter_congr fun a _ => and_comm))
  have h1 := step fun _ => True
  simp only [filter_true_of_mem, implies_true, and_true] at h1
  rw [h1, step fun a => σ a = a]
  exact sum_congr rfl fun v _ => by rw [nsmul_eq_mul, nsmul_eq_mul, key]

/-- A set of points invariant under a fixed-point-free permutation of prime order dividing `p`
has cardinality divisible by `p`. -/
theorem Finset.dvd_card_of_invariant {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [hp : Fact p.Prime] {σ : Equiv.Perm α} (hσ : σ ^ p = 1) (hfree : ∀ a, σ a ≠ a)
    (P : α → Prop) [DecidablePred P] (hP : ∀ a, P (σ a) ↔ P a) : p ∣ Finset.card {a | P a} := by
  have h := Finset.sum_eq_sum_fixed (R := ZMod p) (ZMod.natCast_self p) hσ
    (fun a => if P a then 1 else 0) fun a => if_congr (hP a) rfl rfl
  rw [filter_false_of_mem fun a _ => hfree a, sum_empty, sum_boole] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Inversion of the variable on a periodic code.**  In a ring with `p = 0` let `x ^ (2 p) = 1`.
If a permutation of order `p` moves every crossing, keeps the signs and keeps the numbers of
circles of the states, the Jones state sums at `x` and at `x⁻¹` are equal. -/
theorem jonesAt_inv_eq_of_perm {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    (hR : (p : R) = 0) (x : Rˣ) (hx : x ^ (2 * p) = 1) (D : PD) (o : D.Orientation)
    (σ : Equiv.Perm D.Crossing) (hσ : σ ^ p = 1) (hfree : ∀ c, σ c ≠ c)
    (hsign : ∀ c, D.sign o (σ c) = D.sign o c)
    (hcirc : ∀ s : D.State, D.numCircles (fun c => s (σ c)) = D.numCircles s) :
    jonesAt x⁻¹ D o = jonesAt x D o := by
  classical
  set τ : Equiv.Perm D.State :=
    ⟨fun s => s ∘ σ, fun s => s ∘ σ.symm, fun s => by funext c; simp,
      fun s => by funext c; simp⟩ with hτdef
  have happly : ∀ s : D.State, τ s = s ∘ σ := fun _ => rfl
  have hpow : ∀ (k : ℕ) (s : D.State), (τ ^ k) s = s ∘ (σ ^ k : Equiv.Perm D.Crossing) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [pow_succ', Equiv.Perm.mul_apply, ih, happly, pow_succ]
      rfl
  have hτ : τ ^ p = 1 := by
    ext s c
    rw [hpow, hσ]
    rfl
  have hdvd : ∀ P : D.Crossing → Prop, ∀ [DecidablePred P], (∀ c, P (σ c) ↔ P c) →
      p ∣ Finset.card {c | P c} := fun P _ hP => dvd_card_of_invariant hσ hfree P hP
  have hxp : ∀ {k : ℕ}, p ∣ k → ((x⁻¹ : Rˣ) : R) ^ k = (x : R) ^ k := by
    rintro k ⟨j, rfl⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, pow_mul, pow_mul, inv_pow]
    congr 2
    rw [inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, hx]
  have hterm : ∀ y : Rˣ, ∀ s : D.State,
      ((y : R) ^ Finset.card {c | (τ s) c = true} *
        (-(y : R) - ((y⁻¹ : Rˣ) : R)) ^ (D.numCircles (τ s) - 1)) =
      (y : R) ^ Finset.card {c | s c = true} *
        (-(y : R) - ((y⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
    intro y s
    rw [show (τ s) = fun c => s (σ c) from rfl, hcirc]
    congr 2
    exact card_equiv σ fun c => by simp
  unfold jonesAt
  rw [sum_eq_sum_fixed hR hτ _ (hterm x⁻¹), sum_eq_sum_fixed hR hτ _ (hterm x),
    hxp (hdvd (fun c => D.sign o c = 1) fun c => by rw [hsign]), inv_inv,
    show (x : R) ^ (2 * Finset.card {c | D.sign o c = -1}) =
      ((x⁻¹ : Rˣ) : R) ^ (2 * Finset.card {c | D.sign o c = -1}) from
      (hxp (dvd_mul_of_dvd_right (hdvd (fun c => D.sign o c = -1) fun c => by rw [hsign]) 2)).symm]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [mem_filter] at hs
  rw [hxp (hdvd (fun c => s c = true) fun c => by
    rw [show s (σ c) = s c from congrFun hs.2 c])]
  ring

/-- **The congruence of Murasugi and Traczyk for periodic codes**, in the variable `t ^ (1 / 2)`:
`V (t) - V (t⁻¹)` lies in the ideal generated by `p` and `t ^ p - 1`. -/
theorem jones_sub_invert_mem_of_perm {p : ℕ} [hp : Fact p.Prime] (D : PD) (o : D.Orientation)
    (σ : Equiv.Perm D.Crossing) (hσ : σ ^ p = 1) (hfree : ∀ c, σ c ≠ c)
    (hsign : ∀ c, D.sign o (σ c) = D.sign o c)
    (hcirc : ∀ s : D.State, D.numCircles (fun c => s (σ c)) = D.numCircles s) :
    jones D o - invert (jones D o) ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), T (2 * p : ℤ) - 1} := by
  set I := Ideal.span {(p : ℤ[T;T⁻¹]), T (2 * p : ℤ) - 1}
  rw [← Ideal.Quotient.eq, invert_jones]
  unfold jones
  rw [map_jonesAt, map_jonesAt]
  have hR : (p : ℤ[T;T⁻¹] ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hT : ∀ u : ℤ[T;T⁻¹]ˣ, (u : ℤ[T;T⁻¹]) = T 1 →
      Units.map (Ideal.Quotient.mk I : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹] ⧸ I) u ^ (2 * p) = 1 := by
    intro u hu
    ext
    rw [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe, hu, ← map_pow, T_pow,
      Units.val_one, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    refine Ideal.subset_span (Or.inr ?_)
    simp
  rw [map_inv]
  exact (jonesAt_inv_eq_of_perm hR _ (hT _ (IsUnit.unit_spec _)) D o σ hσ hfree hsign hcirc).symm

end LinkPoly
