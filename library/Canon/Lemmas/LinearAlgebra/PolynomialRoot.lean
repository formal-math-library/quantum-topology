import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot

/-!
# Roots of invertible endomorphisms

An invertible endomorphism of a finite-dimensional vector space over an algebraically closed field
has roots that are polynomials in it, of every order that is not zero in the field.

## Main results

* `Polynomial.exists_dvd_pow_sub_X`
* `Module.End.exists_aeval_pow_eq`
-/

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- A polynomial that does not vanish at zero divides the difference of a power and the variable. -/
theorem Polynomial.exists_dvd_pow_sub_X {m : k[X]} (hm : m.eval 0 ≠ 0) {n : ℕ} (hn : (n : k) ≠ 0) :
    ∃ q : k[X], m ∣ q ^ n - X := by
  classical
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  choose r hr using fun a : k => IsAlgClosed.exists_pow_nat_eq a hn₀
  -- the polynomial with values `r` at the zeros of `m` is a root up to nilpotents
  let q := Lagrange.interpolate m.roots.toFinset id r
  have hq (a : k) (ha : a ∈ m.roots) : X - C a ∣ q ^ n - X := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact (congrArg (· ^ n) (Lagrange.eval_interpolate_at_node (v := id) r
      Function.injective_id.injOn (Multiset.mem_toFinset.2 ha))).trans (hr a)
  have hdvd : m ∣ (q ^ n - X) ^ m.roots.card := by
    have hm₀ : m ≠ 0 := by
      rintro rfl
      exact hm eval_zero
    have h := Multiset.prod_dvd_prod_of_dvd (fun a => X - C a) (fun _ => q ^ n - X) hq
    rw [Multiset.map_const', Multiset.prod_replicate] at h
    have h' := (isUnit_C.2 (leadingCoeff_ne_zero.2 hm₀).isUnit).mul_left_dvd.2 h
    rwa [← (IsAlgClosed.splits m).eq_prod_roots] at h'
  have hx : IsUnit (AdjoinRoot.root m) := by
    have h : AdjoinRoot.mk m (m.divX * X + C (m.eval 0)) = 0 := by
      rw [← coeff_zero_eq_eval_zero, divX_mul_X_add, AdjoinRoot.mk_self]
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_eq_zero_iff_eq_neg] at h
    exact isUnit_of_mul_isUnit_right (h ▸ (hm.isUnit.map _).neg)
  have hnil : IsNilpotent (AdjoinRoot.mk m q ^ n - AdjoinRoot.root m) :=
    ⟨m.roots.card, by rw [← AdjoinRoot.mk_X, ← map_pow, ← map_sub, ← map_pow,
      AdjoinRoot.mk_eq_zero.2 hdvd]⟩
  have hu : IsUnit (AdjoinRoot.mk m q) := by
    rw [← isUnit_pow_iff hn₀.ne', ← sub_add_cancel (AdjoinRoot.mk m q ^ n) (AdjoinRoot.root m)]
    exact hnil.isUnit_add_right_of_commute hx (Commute.all _ _)
  have hn' : IsUnit (n : AdjoinRoot m) := by
    simpa using hn.isUnit.map (AdjoinRoot.of m)
  obtain ⟨y, ⟨-, hy⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (R := AdjoinRoot m)
    (P := X ^ n - C (AdjoinRoot.root m)) (x := AdjoinRoot.mk m q) (by simpa using hnil)
    (by simpa [derivative_X_pow] using hn'.mul (hu.pow (n - 1)))
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨p, AdjoinRoot.mk_eq_zero.1 ?_⟩
  simpa using hy

/-- **Invertible endomorphisms have roots that are polynomials in them.** -/
theorem Module.End.exists_aeval_pow_eq {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {S : Module.End k V} (hS : IsUnit S) {n : ℕ} (hn : (n : k) ≠ 0) :
    ∃ q : k[X], aeval S q ^ n = S := by
  have h₀ : (minpoly k S).eval 0 ≠ 0 := fun h => by
    obtain ⟨v, hv, hv₀⟩ := (Module.End.hasEigenvalue_of_isRoot h).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
    exact hv₀ (((Module.End.isUnit_iff S).1 hS).injective (hv.trans (map_zero S).symm))
  obtain ⟨q, p, hp⟩ := exists_dvd_pow_sub_X h₀ hn
  have h := congrArg (aeval S) hp
  rw [map_mul, minpoly.aeval, zero_mul, map_sub, map_pow, aeval_X] at h
  exact ⟨q, sub_eq_zero.1 h⟩
