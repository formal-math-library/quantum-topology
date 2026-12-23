/-
Operators with a symmetry of their eigenvalues.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Operators with a symmetry of their eigenvalues

An automorphism that multiplies an operator by `i` turns its eigenvalues, so a non-zero eigenvalue
gives three others.  An automorphism that multiplies an operator by `-1` exchanges its eigenspaces
for `p` and for `-p`.  If an operator moves through a pairing of two spaces and the eigenspaces on
one of them are lines, then all vectors there act on some eigenspace of the other as multiples of a
given one.

## Main results

* `FurtherProofs.SingularDetection.four_le_finrank_of_turn`
* `FurtherProofs.SingularDetection.finrank_maxGenEigenspace_le`
* `FurtherProofs.SingularDetection.exists_forall_apply_eq_smul`
-/

open Module Polynomial

namespace FurtherProofs.SingularDetection

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A non-zero eigenvalue of an operator that an automorphism multiplies by `i` is one of four. -/
theorem four_le_finrank_of_turn {R : End ℂ V} {T : V ≃ₗ[ℂ] V}
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) {z : ℂ} (hz : z ≠ 0)
    (hR : R.maxGenEigenspace z ≠ ⊥) : 4 ≤ finrank ℂ V := by
  have h : R.HasEigenvalue z := End.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ V) fun h =>
    hR ((End.maxGenEigenspace_eq_genEigenspace_finrank R z).trans h)
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have h1 (x : V) : R (T x) = (-Complex.I) • T (R x) := by
    rw [hT, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h2 (k : ℕ) : R.HasEigenvector ((-Complex.I) ^ k * z) ((T ^ k) v) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ' T]
      refine End.hasEigenvector_iff.2
        ⟨End.mem_eigenspace_iff.2 ?_, fun h3 => ih.2 (by simpa using h3)⟩
      show R (T ((T ^ k) v)) = _
      rw [h1, ih.apply_eq_smul, map_smul, smul_smul, ← mul_assoc, ← pow_succ']
      rfl
  have h3 : Function.Injective fun k : Fin 4 => (-Complex.I) ^ (k : ℕ) * z := fun k l h => by
    have h4 := mul_right_cancel₀ hz h
    fin_cases k <;> fin_cases l <;> simp [pow_succ, Complex.ext_iff] at h4 ⊢ <;> norm_num at h4
  simpa using (End.eigenvectors_linearIndependent' R _ h3 _ fun k => h2 k).fintype_card_le_finrank

/-- An automorphism that multiplies an operator by `-1` carries its generalised eigenspaces to those
of the opposite eigenvalues. -/
theorem finrank_maxGenEigenspace_le {P : End ℂ V} {T : V ≃ₗ[ℂ] V} (hT : ∀ x, T (P x) = -P (T x))
    (p : ℂ) : finrank ℂ ↥(P.maxGenEigenspace p) ≤ finrank ℂ ↥(P.maxGenEigenspace (-p)) := by
  refine (LinearEquiv.finrank_map_eq T _).ge.trans (Submodule.finrank_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace P p x).1 hx
  have h (j : ℕ) (y : V) : ((P - -p • 1) ^ j) (T y) = (-1 : ℂ) ^ j • T (((P - p • 1) ^ j) y) := by
    induction j generalizing y with
    | zero => simp
    | succ j ih =>
      have h1 : (P - -p • 1) (T y) = T (-(P - p • 1) y) := by simp [hT, add_comm]
      rw [pow_succ (P - -p • 1), pow_succ (P - p • 1), pow_succ (-1 : ℂ)]
      show ((P - -p • 1) ^ j) ((P - -p • 1) (T y)) = _ • T (((P - p • 1) ^ j) ((P - p • 1) y))
      rw [h1, ih, map_neg, map_neg, mul_smul, neg_one_smul]
  refine (End.mem_maxGenEigenspace P _ _).2 ⟨k, (h k x).trans ?_⟩
  rw [hk, map_zero, smul_zero]

section Pairing

omit [FiniteDimensional ℂ V]

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {P : End ℂ V}
  {Q : End ℂ U} {R : U →ₗ[ℂ] V →ₗ[ℂ] W}

private theorem aeval_X_sub_C_pow (S : End ℂ V) (r : ℂ) (n : ℕ) :
    aeval S ((X - C r) ^ n) = (S - r • 1) ^ n := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- A pairing that an operator moves through vanishes on generalised eigenspaces of different
eigenvalues. -/
private theorem apply_eq_zero_of_ne (hR : ∀ u x, R (Q u) x = R u (P x)) {p q : ℂ} (hpq : p ≠ q)
    {u : U} (hu : u ∈ Q.maxGenEigenspace q) {x : V} (hx : x ∈ P.maxGenEigenspace p) :
    R u x = 0 := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace P p x).1 hx
  obtain ⟨l, hl⟩ := (End.mem_maxGenEigenspace Q q u).1 hu
  have h1 (f : ℂ[X]) (u : U) (x : V) : R (aeval Q f u) x = R u (aeval P f x) := by
    induction f using Polynomial.induction_on' generalizing u with
    | add f g hf hg => simp [hf, hg]
    | monomial n a =>
      have h2 (n : ℕ) (u : U) : R ((Q ^ n) u) x = R u ((P ^ n) x) := by
        induction n generalizing u x with
        | zero => rfl
        | succ n ih => rw [pow_succ, pow_succ', End.mul_apply, End.mul_apply, ih, hR]
      simp [aeval_monomial, h2, Algebra.algebraMap_eq_smul_one]
  obtain ⟨a, b, hab⟩ : IsCoprime ((X - C p) ^ k) ((X - C q) ^ l) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hpq).isUnit).pow
  have h2 := congrArg (fun f => aeval P f x) hab
  rw [map_add, map_mul, aeval_X_sub_C_pow, LinearMap.add_apply, End.mul_apply, hk, map_zero,
    zero_add, map_one, End.one_apply] at h2
  rw [← h2, ← h1, map_mul, aeval_X_sub_C_pow, End.mul_apply, hl, map_zero, map_zero,
    LinearMap.zero_apply]

/-- Let the eigenspaces of the operator `Q` of `U` be lines and let `u ≠ 0`.  Then there is an
eigenvalue `p` of `Q` as follows.  In every pairing of `U` and `V` through which `Q` and the
operator `P` of `V` move, all vectors of `U` act on the generalised eigenspace of `P` for `p` as
multiples of `u`. -/
theorem exists_forall_apply_eq_smul [FiniteDimensional ℂ U]
    (hQ : ∀ p, finrank ℂ ↥(Q.maxGenEigenspace p) ≤ 1) {u : U} (hu : u ≠ 0) :
    ∃ p, Q.maxGenEigenspace p ≠ ⊥ ∧ ∃ c : U → ℂ, ∀ R : U →ₗ[ℂ] V →ₗ[ℂ] W,
      (∀ v x, R (Q v) x = R v (P x)) → ∀ v, ∀ x ∈ P.maxGenEigenspace p, R v x = c v • R u x := by
  have key (v : U) : ∃ f : ℂ →₀ U, (∀ q, f q ∈ Q.maxGenEigenspace q) ∧ (f.sum fun _ y => y) = v ∧
      ∀ R : U →ₗ[ℂ] V →ₗ[ℂ] W, (∀ v x, R (Q v) x = R v (P x)) →
        ∀ p, ∀ x ∈ P.maxGenEigenspace p, R v x = R (f p) x := by
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q.maxGenEigenspace v).1
      (End.iSup_maxGenEigenspace_eq_top Q ▸ Submodule.mem_top)
    refine ⟨f, hf, rfl, fun R hR p x hx => ?_⟩
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_single p (fun q _ hq => apply_eq_zero_of_ne hR hq.symm (hf q) hx)
      fun hp => ?_
    rw [Finsupp.notMem_support_iff.1 hp, map_zero, LinearMap.zero_apply]
  choose f hf hfu hfR using key
  obtain ⟨p, hp⟩ : ∃ p, f u p ≠ 0 := by
    by_contra! h
    exact hu ((hfu u).symm.trans (by simp [Finsupp.sum, h]))
  have h2 : (⟨f u p, hf u p⟩ : Q.maxGenEigenspace p) ≠ 0 := fun h => hp (congrArg Subtype.val h)
  choose c hc using fun v => (finrank_eq_one_iff_of_nonzero' _ h2).1
    ((hQ p).antisymm (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, h2⟩)) ⟨f v p, hf v p⟩
  refine ⟨p, (Submodule.ne_bot_iff _).2 ⟨_, hf u p, hp⟩, c, fun R hR v x hx => ?_⟩
  have h3 : c v • f u p = f v p := congrArg Subtype.val (hc v)
  rw [hfR v R hR p x hx, ← h3, map_smul, LinearMap.smul_apply, ← hfR u R hR p x hx]

end Pairing

end FurtherProofs.SingularDetection
