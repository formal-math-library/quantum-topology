/-
Interlaced chords are crossing chords.
-/
import Canon.FareySet.Basic
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Layering
import Mathlib.Order.Circular.ZMod

/-!
# Interlaced chords

The proof that parallels of mutants have the same polynomials uses chords of a circle with `N`
marked points and calls two chords interlaced, `LinkPoly.Mutation.Interlaced`, when exactly one end
of the second lies between the ends of the first in the order `0, …, N - 1`.

* `Published3.Links.crosses_iff_interlaced`: chords cross, `FareySet.Crosses`, for the cyclic order
  of the points, exactly when they are interlaced and have no common end.
* `Published3.Links.interlaced_iff_crosses`: for chords without a common end both are the same.
-/

open LinkPoly.Mutation

namespace Published3.Links

/-- The cyclic order of the integers modulo `N` in terms of their representatives. -/
private theorem sbtw_zmod_iff {N : ℕ} [NeZero N] (a b c : ZMod N) :
    sbtw a b c ↔ a.val < b.val ∧ b.val < c.val ∨ b.val < c.val ∧ c.val < a.val ∨
      c.val < a.val ∧ a.val < b.val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact Fin.sbtw_iff

/-- Two chords cross exactly when they are interlaced and have no end in common. -/
theorem crosses_iff_interlaced {N : ℕ} [NeZero N] (p q p' q' : ZMod N) :
    FareySet.Crosses s(p, q) s(p', q') ↔
      Interlaced p q p' q' ∧ p' ≠ p ∧ p' ≠ q ∧ q' ≠ p ∧ q' ≠ q := by
  have key : FareySet.Crosses s(p, q) s(p', q') ↔
      (sbtw p p' q ∧ sbtw q q' p) ∨ (sbtw p q' q ∧ sbtw q p' p) := by
    constructor
    · rintro ⟨a, b, c, d, hab, hcd, h1, h2⟩
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rintro (h | h)
      · exact ⟨p, q, p', q', rfl, rfl, h⟩
      · exact ⟨p, q, q', p', rfl, Sym2.eq_swap, h⟩
  rw [key]
  simp only [sbtw_zmod_iff, Interlaced, Between, ne_eq, ← (ZMod.val_injective N).eq_iff]
  omega

/-- **Interlaced chords cross.**  Two chords of a circle with `N` marked points that have no end in
common are interlaced exactly when they cross. -/
theorem interlaced_iff_crosses {N : ℕ} [NeZero N] {p q p' q' : ZMod N} (hpp : p' ≠ p) (hpq : p' ≠ q)
    (hqp : q' ≠ p) (hqq : q' ≠ q) :
    Interlaced p q p' q' ↔ FareySet.Crosses s(p, q) s(p', q') :=
  ((crosses_iff_interlaced p q p' q').trans
    (and_iff_left ⟨hpp, hpq, hqp, hqq⟩)).symm

end Published3.Links
