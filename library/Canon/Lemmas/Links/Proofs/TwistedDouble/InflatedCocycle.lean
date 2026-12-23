/-
Two forms of the 3-cocycles inflated from a cyclic quotient.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.Cocycle
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Published.TwistedDouble.InflatedCocycle

/-!
# Three-cocycles inflated from a cyclic quotient

For a homomorphism `π` from a group to the cyclic group of order `n` there are two forms of the
3-cocycle inflated from the `u`-th power of the standard cocycle.  With `[j]` for the
representative of a residue in `0, …, n - 1`, one has the value
`exp (2πi u / n · [π c] · ⌊([π a] + [π b]) / n⌋)` at `(a, b, c)` and the other
`exp (2πi u / n · [π a] · ⌊([π b] + [π c]) / n⌋)`.  Each is the other with the order of the
arguments reversed.  They differ for the group of order three, but they are always cohomologous: the
2-cochain `(a, b) ↦ exp (2πi u / n² · [π a] [π b])` has their quotient as its coboundary.  So they
twist the graded vector spaces to equivalent tensor categories.
-/

open Complex groupCohomology TensorCat TensorCat.MignardSchauenburg

namespace Published.Links.TwistedDouble

open Published.TwistedDouble

variable {n : ℕ} [NeZero n] {G : Type*} [Group G] (π : G →* Multiplicative (ZMod n))

/-- The carry of two residues, as a quotient. -/
theorem val_add_val_eq (j k : ZMod n) :
    j.val + k.val = (j + k).val + n * ((j.val + k.val) / n) := by
  rw [ZMod.val_add]
  exact (Nat.mod_add_div _ _).symm

/-- The value of `TensorCat.MignardSchauenburg.inflCocycle` as a root of unity. -/
theorem val_inflCocycle (u : ℕ) (a b c : G) :
    ((inflCocycle π u).1 a b c : ℂ) = (exp (2 * Real.pi * I / n) ^
      ((π a).toAdd.val * (((π b).toAdd.val + (π c).toAdd.val) / n))) ^ u := by
  change ((inflRoot n u ^ (n * ((π a).toAdd.val *
    (((π b).toAdd.val + (π c).toAdd.val) / n))) : ℂˣ) : ℂ) = _
  rw [inflRoot_pow, mul_left_comm, rootChar_sq_mul, val_rootChar, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast, ← exp_nat_mul, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The value of `Published.TwistedDouble.inflatedCocycle` as a root of unity. -/
theorem val_inflatedCocycle (u : ℤ) (a b c : G) :
    ((inflatedCocycle π u).1 a b c : ℂ) = (exp (2 * Real.pi * I / n) ^
      ((π c).toAdd.val * (((π a).toAdd.val + (π b).toAdd.val) / n))) ^ u := by
  rw [← exp_eq_pow_carry n _ _ _ _ (val_add_val_eq (π a).toAdd (π b).toAdd)]
  exact Units.val_zpow_eq_zpow_val _ _

/-- The 3-cocycle `TensorCat.MignardSchauenburg.inflCocycle` is
`Published.TwistedDouble.inflatedCocycle` with the order of the arguments reversed.  The exponent
of the first is a natural number and that of the second an integer; only their residues modulo the
order of the cyclic group matter. -/
theorem inflCocycle_apply_eq_inflatedCocycle {u : ℕ} {v : ℤ} (h : (u : ZMod n) = (v : ZMod n))
    (a b c : G) : (inflCocycle π u).1 a b c = (inflatedCocycle π v).1 c b a := by
  refine Units.ext ?_
  rw [val_inflCocycle, val_inflatedCocycle, Nat.add_comm (π c).toAdd.val]
  have h1 : exp (2 * Real.pi * I / n) ^ n = 1 := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), exp_two_pi_mul_I]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (u : ℤ) v n).1 (by exact_mod_cast h)
  rw [show v = u + n * t by omega, zpow_add₀ (pow_ne_zero _ (exp_ne_zero _)), zpow_mul,
    zpow_natCast, zpow_natCast, pow_right_comm _ _ n, h1, one_pow, one_zpow, mul_one]

/-- The two 3-cocycles differ in general: for the identity of the group of order three they have
different values at `(1, 2, 2)`. -/
theorem inflCocycle_ne_inflatedCocycle :
    inflCocycle (.id (Multiplicative (ZMod 3))) 1 ≠ inflatedCocycle (.id _) 1 := fun h => by
  have h1 := congrArg (fun ω => ((ω.1 (.ofAdd 1) (.ofAdd 2) (.ofAdd 2) : ℂˣ) : ℂ)) h
  simp only [val_inflCocycle, val_inflatedCocycle, pow_one, zpow_one] at h1
  exact absurd ((isPrimitiveRoot_exp 3 (by decide)).pow_inj (i := 1) (j := 2) (by decide)
    (by decide) h1) (by decide)

/-- The 3-cocycles `TensorCat.MignardSchauenburg.inflCocycle` and
`Published.TwistedDouble.inflatedCocycle` are cohomologous: they differ by the coboundary of the
2-cochain `(a, b) ↦ exp (2πi u / n² · [π a] [π b])`. -/
theorem inflCocycle_mul_inflatedScalar {u : ℕ} {v : ℤ} (h : (u : ZMod n) = (v : ZMod n))
    (a b c : G) :
    (inflCocycle π u).1 a b c * VecG.inflatedScalar π (inflRoot n u) b c *
        VecG.inflatedScalar π (inflRoot n u) a (b * c) =
      (inflatedCocycle π v).1 a b c * VecG.inflatedScalar π (inflRoot n u) a b *
        VecG.inflatedScalar π (inflRoot n u) (a * b) c := by
  rw [← inflCocycle_apply_eq_inflatedCocycle π h]
  simp only [inflCocycle, VecG.inflatedCocycle_apply, VecG.inflatedScalar, cyclicAssoc,
    cyclicBraid, ← pow_add, map_mul]
  congr 1
  have hab := val_toAdd_mul (π a) (π b)
  have hbc := val_toAdd_mul (π b) (π c)
  rw [Nat.add_comm (π b).toAdd.val (π a).toAdd.val]
  linear_combination (π a).toAdd.val * hbc - (π c).toAdd.val * hab

/-- The 3-cocycles `TensorCat.MignardSchauenburg.inflCocycle` and
`Published.TwistedDouble.inflatedCocycle` twist the graded vector spaces to equivalent tensor
categories. -/
theorem isTensorEquivalent_vecG {u : ℕ} {v : ℤ} (h : (u : ZMod n) = (v : ZMod n)) :
    IsTensorEquivalent ℂ (VecG ℂ (inflatedCocycle π v)) (VecG ℂ (inflCocycle π u)) :=
  VecG.isTensorEquivalent_of_cohomologous _ (inflCocycle_mul_inflatedScalar π h)

end Published.Links.TwistedDouble
