/-
The cohomology ring of projective space and its quantum deformation.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The quantum cohomology ring of projective space

The ring `ℂ[ω]/(ω^{n+1} - q)` with the coefficient of `ω^n` as integral is a Frobenius algebra, in
which `ω^i` and `ω^j` with `i, j ≤ n` pair to `1` for `i + j = n` and to `0` otherwise.

## Main definitions

* `FurtherTheory.ProjectiveSpaceRing`, `FurtherTheory.ProjectiveSpaceRing.integral`.

## Main results

* `integral_root_pow`, `eq_zero_of_integral_mul`: the pairing and that it is nondegenerate.
* `isReduced_iff`: there are no nilpotent elements exactly for `q ≠ 0`, if `n ≠ 0`.
-/

open Polynomial

noncomputable section

namespace FurtherTheory

/-- The ring `ℂ[ω]/(ω^{n+1} - q)`. -/
abbrev ProjectiveSpaceRing (n : ℕ) (q : ℂ) : Type := AdjoinRoot (X ^ (n + 1) - C q : ℂ[X])

namespace ProjectiveSpaceRing

variable {n : ℕ} {q : ℂ}

/-- The polynomial is monic. -/
theorem monic (n : ℕ) (q : ℂ) : (X ^ (n + 1) - C q : ℂ[X]).Monic :=
  monic_X_pow_sub_C q n.succ_ne_zero

instance : Module.Finite ℂ (ProjectiveSpaceRing n q) := (monic n q).finite_adjoinRoot

/-- The coefficient of `ω^n`. -/
def integral (n : ℕ) (q : ℂ) : ProjectiveSpaceRing n q →ₗ[ℂ] ℂ :=
  (lcoeff ℂ n).comp (AdjoinRoot.modByMonicHom (monic n q))

/-- The class of the hyperplane. -/
abbrev root (n : ℕ) (q : ℂ) : ProjectiveSpaceRing n q := AdjoinRoot.root _

/-- The relation. -/
theorem root_pow_succ (n : ℕ) (q : ℂ) : root n q ^ (n + 1) = algebraMap ℂ _ q := by
  have h := AdjoinRoot.mk_self (f := (X ^ (n + 1) - C q : ℂ[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

/-- The integral of a polynomial of degree at most `n`. -/
theorem integral_mk {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    integral n q (AdjoinRoot.mk _ p) = p.coeff n := by
  rw [integral, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply,
    (modByMonic_eq_self_iff (monic n q)).2]
  rw [degree_X_pow_sub_C n.succ_pos]
  exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast n.lt_succ_self)

/-- **The integrals of the powers of the hyperplane class.** -/
theorem integral_root_pow {k : ℕ} (hk : k ≤ 2 * n) :
    integral n q (root n q ^ k) = if k = n then 1 else 0 := by
  have h : ∀ k ≤ n, integral n q (root n q ^ k) = if k = n then 1 else 0 := fun k hk => by
    rw [root, ← AdjoinRoot.mk_X, ← map_pow, integral_mk (by simpa using hk), coeff_X_pow]
    simp only [eq_comm]
  rcases le_or_gt k n with hkn | hkn
  · exact h k hkn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have e : root n q ^ (n.succ + m) = q • root n q ^ m :=
      (pow_add _ _ _).trans ((congrArg (· * _) (root_pow_succ n q)).trans (Algebra.smul_def _ _).symm)
    rw [e, map_smul, h m (by omega), if_neg (by omega), if_neg (by omega), smul_zero]

/-- **The pairing is nondegenerate.** -/
theorem eq_zero_of_integral_mul {a : ProjectiveSpaceRing n q}
    (ha : ∀ b, integral n q (a * b) = 0) : a = 0 := by
  let p := AdjoinRoot.modByMonicHom (monic n q) a
  have hp : p.natDegree < n + 1 := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    have h1 : (X ^ (n + 1) - C q : ℂ[X]).natDegree = n + 1 := natDegree_X_pow_sub_C
    have h := natDegree_modByMonic_lt f (monic n q) fun h => by simp [h] at h1
    rwa [h1] at h
  have hap : a = ∑ i ∈ Finset.range (n + 1), p.coeff i • root n q ^ i := by
    conv_lhs => rw [← AdjoinRoot.mk_leftInverse (monic n q) a]
    change AdjoinRoot.mk _ p = _
    conv_lhs => rw [p.as_sum_range' (n + 1) hp]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  have hc : ∀ j ≤ n, p.coeff j = 0 := fun j hj => by
    have h := ha (root n q ^ (n - j))
    rw [hap, Finset.sum_mul, map_sum, Finset.sum_eq_single j] at h
    · rwa [smul_mul_assoc, ← pow_add, map_smul, integral_root_pow (by omega), if_pos (by omega),
        smul_eq_mul, mul_one] at h
    · intro i hi hij
      have := Finset.mem_range.1 hi
      rw [smul_mul_assoc, ← pow_add, map_smul, integral_root_pow (by omega), if_neg (by omega),
        smul_zero]
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  rw [hap]
  exact Finset.sum_eq_zero fun i hi => by
    rw [hc i (by have := Finset.mem_range.1 hi; omega), zero_smul]

/-- **There are no nilpotent elements exactly for `q ≠ 0`**, if the space is not a point. -/
theorem isReduced_iff (hn : n ≠ 0) : IsReduced (ProjectiveSpaceRing n q) ↔ q ≠ 0 := by
  refine ⟨fun h hq => ?_, fun hq => ?_⟩
  · have h0 : IsNilpotent (root n q) := ⟨n + 1, by rw [root_pow_succ, hq, map_zero]⟩
    have h1 := integral_root_pow (n := n) (q := q) (k := n) (by omega)
    rw [h.eq_zero _ h0, zero_pow hn, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  · have hs := separable_X_pow_sub_C (n := n + 1) q (by exact_mod_cast n.succ_ne_zero) hq
    exact (Ideal.isRadical_iff_quotient_reduced _).1
      (isRadical_iff_span_singleton.1 hs.squarefree.isRadical)

end ProjectiveSpaceRing

end FurtherTheory
