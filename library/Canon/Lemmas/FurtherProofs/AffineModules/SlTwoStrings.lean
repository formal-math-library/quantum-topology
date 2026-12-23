/-
Strings of weight vectors in finite-dimensional representations of an sl₂ triple.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.FurtherProofs.AffineModules.Lowered
import Mathlib.Algebra.Lie.Sl2

/-!
# Strings in representations of an `sl₂` triple

In a finite-dimensional representation of an `sl₂` triple `h`, `e`, `f` the reflection of a weight
exchanges the lengths of the strings through a vector: a vector of weight `p - q` killed by
`e ^ (q + 1)` is killed by `f ^ (p + 1)`.

## Main results

* `IsSl2Triple.rep_e_pow_f`: raising a lowered vector.
* `IsSl2Triple.rep_pow_f_eq_zero`: the reflection of strings.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

open LieAlgebra

variable {k L V : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [AddCommGroup V]
  [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V) {h e f : L} (t : IsSl2Triple h e f)

include t in
/-- The weights of lowered vectors. -/
theorem rep_h_pow_f {z : V} {μ : k} (hz : ρ h z = μ • z) (n : ℕ) :
    ρ h ((ρ f ^ n) z) = (μ - 2 * n) • (ρ f ^ n) z := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, rep_apply_apply, ih, t.lie_lie_smul_f k, map_neg, map_smul,
      map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
    push_cast
    module

include t in
/-- Raising a lowered vector. -/
theorem rep_e_pow_f {z : V} {μ : k} (hz : ρ h z = μ • z) (n : ℕ) :
    ρ e ((ρ f ^ (n + 1)) z) = (ρ f ^ (n + 1)) (ρ e z) + ((n + 1) * (μ - n)) • (ρ f ^ n) z := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, rep_apply_apply, t.lie_e_f, hz]
    simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, rep_apply_apply, ih, t.lie_e_f, rep_h_pow_f ρ t hz,
      map_add, map_smul, ← Module.End.mul_apply, ← pow_succ', ← Module.End.mul_apply (ρ f),
      ← pow_succ']
    push_cast
    module

include t in
/-- A vector on which `e f` and `h` are negative is not killed by a power of `f`. -/
theorem eq_zero_of_rep_neg {n : ℕ} {a b : ℕ} (hb : b ≠ 0) {y : V} (hy : ρ h y = -(a : k) • y)
    (hef : ρ e (ρ f y) = -(b : k) • y) (hn : (ρ f ^ n) y = 0) : y = 0 := by
  induction n generalizing a b y with
  | zero => simpa using hn
  | succ n ih =>
    have h1 := rep_h_pow_f ρ t hy 1
    have h2 : ρ f y = 0 := ih (a := a + 2) (b := a + b + 2) (by omega)
      (by simpa [sub_eq_add_neg, add_comm] using h1)
      (by
        rw [rep_apply_apply, hef, t.lie_e_f, show ρ h (ρ f y) = _ by simpa using h1, map_smul]
        push_cast
        module) (by rwa [pow_succ, Module.End.mul_apply] at hn)
    rw [h2, map_zero, eq_comm, smul_eq_zero, neg_eq_zero, Nat.cast_eq_zero] at hef
    exact hef.resolve_left hb

include t in
/-- **Reflection of strings**: in a finite-dimensional representation a vector of weight `p - q`
killed by `e ^ (q + 1)` is killed by `f ^ (p + 1)`. -/
theorem rep_pow_f_eq_zero [FiniteDimensional k V] {z : V} {p q : ℕ} (hz : ρ h z = ((p : k) - q) • z)
    (he : (ρ e ^ (q + 1)) z = 0) : (ρ f ^ (p + 1)) z = 0 := by
  obtain ⟨N, hN⟩ : IsNilpotent (ρ f) := isNilpotent_of_lie_eq_smul (c := (-2 : k))
    (neg_ne_zero.2 two_ne_zero) (H := ρ h) <| by
      rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, t.lie_lie_smul_f k, map_neg,
        map_smul, neg_smul]
  have h0 : ∀ {p q : ℕ} {z : V}, ρ h z = ((p : k) - q) • z → (ρ f ^ (p + 2)) (ρ e z) = 0 →
      (ρ f ^ (p + 1)) z = 0 := fun {p q z} hz h1 => by
    have h2 := rep_e_pow_f ρ t hz (p + 1)
    rw [h1, zero_add] at h2
    refine eq_zero_of_rep_neg ρ t (n := N) (a := p + q + 2) (b := (p + 2) * (q + 1))
      (by positivity) ?_ ?_ (by rw [hN]; rfl)
    · rw [rep_h_pow_f ρ t hz]
      push_cast
      congr 1
      ring
    · rw [← Module.End.mul_apply (ρ f), ← pow_succ', h2]
      push_cast
      congr 1
      ring
  induction q generalizing p z with
  | zero =>
    refine h0 hz ?_
    rw [show ρ e z = 0 by simpa using he, map_zero]
  | succ q ih =>
    refine h0 hz (ih (p := p + 1) (z := ρ e z) ?_ (by rwa [pow_succ, Module.End.mul_apply] at he))
    rw [rep_apply_apply, hz, t.lie_h_e_smul k, map_smul, map_smul, LinearMap.smul_apply]
    push_cast
    module

end IsSl2Triple
