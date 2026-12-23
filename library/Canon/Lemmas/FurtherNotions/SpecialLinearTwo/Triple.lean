/-
Operators with the commutators of `sl₂` on a finite-dimensional space.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Module

/-!
# Operators with the commutators of `sl₂`

Powers of an operator that shifts the eigenvalues of another one; in a finite-dimensional space they
kill an eigenvector in the end.

## Main results

* `FurtherNotions.SpecialLinearTwo.exists_eq_natCast`: the eigenvalue of a vector that `e` kills is a
  natural number `N`, and `f ^ (N + 1)` kills the vector.
-/

noncomputable section

namespace FurtherNotions.SpecialLinearTwo

section Algebra

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {a b t : A}

/-- An element that shifts the eigenvalues of `t` by `μ`: its powers. -/
theorem mul_pow_shift {μ : k} (h : t * b = b * t + μ • b) (j : ℕ) :
    t * b ^ j = b ^ j * t + (j * μ) • b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h, mul_add, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- The commutator of `e` with a power of `f`. -/
theorem mul_pow_succ (hab : a * b = b * a + t) (htb : t * b = b * t + (-2 : k) • b) (j : ℕ) :
    a * b ^ (j + 1) = b ^ (j + 1) * a + (j + 1 : k) • (b ^ j * t) - (j * (j + 1) : k) • b ^ j := by
  induction j with
  | zero => simp [hab]
  | succ j ih =>
    rw [pow_succ b (j + 1), ← mul_assoc, ih, sub_mul, add_mul, mul_assoc, hab, smul_mul_assoc,
      smul_mul_assoc, mul_assoc (b ^ j), htb, ← pow_succ]
    simp only [mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ, smul_add, smul_smul]
    push_cast
    module

end Algebra

section Operators

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {e f h : Module.End k V}

/-- An operator that shifts eigenvalues kills an eigenvector in the end. -/
theorem exists_pow_apply_eq_zero {μ : k} (hμ : μ ≠ 0) (hf : h * f = f * h + μ • f) {n : k} {v : V}
    (hv : v ≠ 0) (hh : h v = n • v) :
    ∃ m : ℕ, (f ^ m) v ≠ 0 ∧ f ((f ^ m) v) = 0 ∧ h ((f ^ m) v) = (n + m * μ) • (f ^ m) v := by
  have hE (j : ℕ) : h ((f ^ j) v) = (n + j * μ) • (f ^ j) v := by
    have h1 := LinearMap.congr_fun (mul_pow_shift hf j) v
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hh, map_smul] at h1
    rw [h1, add_smul]
  have h0 : ∃ j, (f ^ j) v = 0 := by
    by_contra! h0
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => n + j * μ) (fun i j hij => ?_)
      (fun j => ?_) (Module.End.finite_hasEigenvalue h)
    · exact Nat.cast_injective (mul_right_cancel₀ hμ (add_left_cancel hij))
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hE j), h0 j⟩)
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h0 = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h1 => hv (by simpa [h1] using Nat.find_spec h0)
  refine ⟨m, Nat.find_min h0 (by omega), ?_, hE m⟩
  rw [← Module.End.mul_apply, ← pow_succ', ← hm]
  exact Nat.find_spec h0

/-- **The eigenvalue of a vector that `e` kills** is a natural number `N`, and `f ^ (N + 1)` kills
the vector. -/
theorem exists_eq_natCast (hef : e * f = f * e + h) (hf : h * f = f * h + (-2 : k) • f) {n : k}
    {v : V} (hv : v ≠ 0) (he : e v = 0) (hh : h v = n • v) :
    ∃ N : ℕ, n = N ∧ (f ^ (N + 1)) v = 0 := by
  obtain ⟨N, h1, h2, -⟩ := exists_pow_apply_eq_zero (by norm_num) hf hv hh
  refine ⟨N, ?_, by rwa [pow_succ', Module.End.mul_apply]⟩
  have h3 := LinearMap.congr_fun (mul_pow_succ hef hf N) v
  rw [Module.End.mul_apply, pow_succ', Module.End.mul_apply, h2, map_zero] at h3
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, he, map_zero,
    LinearMap.smul_apply, hh, map_smul, zero_add, smul_smul, ← sub_smul] at h3
  have h4 := (smul_eq_zero.1 h3.symm).resolve_right h1
  have h5 : ((N : k) + 1) * (n - N) = 0 := by rw [← h4]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (Nat.cast_add_one_ne_zero N))

end Operators

end FurtherNotions.SpecialLinearTwo

end
