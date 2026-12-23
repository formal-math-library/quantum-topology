/-
Extension of symmetric polynomials to invariant polynomials on matrices.
-/
import Canon.Lemmas.LieSuper.SlTrace.Invariant
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.NoncommRing

/-!
# Extension of symmetric polynomials

The traces of the powers of the generic matrix are invariant and restrict to the power sums, which
generate the symmetric polynomials over a ring containing `ℚ`. So every symmetric polynomial is
the restriction of an invariant one.

## Main definitions and results

* `MatrixInvariant.invariants`
* `MatrixInvariant.exists_mem_invariants_restrict_eq`
* `MatrixInvariant.extend`: the invariant extension of a symmetric polynomial.
* `MatrixInvariant.eq_extend`: it is the only one.
-/

noncomputable section

open Finset MvPolynomial

namespace MatrixInvariant

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Type*) [CommRing K]

/-- The polynomials on matrices killed by all derivations `ad E_ab`, `a ≠ b`. -/
def invariants : Subalgebra K (MvPolynomial (ι × ι) K) where
  carrier := {p | ∀ a b, a ≠ b → adDerivation a b p = 0}
  mul_mem' hp hq a b hab := by simp [hp a b hab, hq a b hab]
  add_mem' hp hq a b hab := by simp [hp a b hab, hq a b hab]
  algebraMap_mem' r a b _ := by simp

variable {ι K}

omit [DecidableEq ι] in
theorem mem_invariants {p : MvPolynomial (ι × ι) K} :
    p ∈ invariants ι K ↔ ∀ a b, a ≠ b → adDerivation a b p = 0 :=
  Iff.rfl

/-- The derivative of the generic matrix is its bracket with `E_ab`. -/
theorem map_adDerivation_mvPolynomialX (a b : ι) :
    (Matrix.mvPolynomialX ι ι K).map (adDerivation a b) =
      Matrix.single a b 1 * Matrix.mvPolynomialX ι ι K -
        Matrix.mvPolynomialX ι ι K * Matrix.single a b 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mvPolynomialX_apply, adDerivation_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.single_apply, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, Prod.ext_iff, ite_and]
  by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj, eq_comm (a := i), eq_comm (a := j)]

/-- The traces of the powers of the generic matrix are invariant. -/
theorem trace_pow_mem_invariants (k : ℕ) :
    Matrix.trace (Matrix.mvPolynomialX ι ι K ^ k) ∈ invariants ι K := by
  intro a b _
  set M := Matrix.mvPolynomialX ι ι K
  set E := Matrix.single a b (1 : MvPolynomial (ι × ι) K)
  set D := adDerivation (K := K) a b
  have hmap : ∀ A B : Matrix ι ι (MvPolynomial (ι × ι) K),
      (A * B).map D = A.map D * B + A * B.map D := fun A B => by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
      smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hpow : ∀ k, (M ^ k).map D = E * M ^ k - M ^ k * E := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, mul_one, one_mul, sub_self]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.one_apply, apply_ite D]
    | succ k ih =>
      rw [pow_succ, hmap, ih, map_adDerivation_mvPolynomialX]
      change (E * M ^ k - M ^ k * E) * M + M ^ k * (E * M - M * E) = _
      noncomm_ring
  have h : D (Matrix.trace (M ^ k)) = Matrix.trace ((M ^ k).map D) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  rw [h, hpow, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The trace of a power restricts to the power sum. -/
theorem restrict_trace_pow (k : ℕ) :
    restrict (Matrix.trace (Matrix.mvPolynomialX ι ι K ^ k)) = psum ι K k := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  change Matrix.trace ((restrict (ι := ι) (K := K)).toRingHom.mapMatrix _) = _
  rw [map_pow]
  have h : (restrict (ι := ι) (K := K)).toRingHom.mapMatrix (Matrix.mvPolynomialX ι ι K) =
      Matrix.diagonal fun i => X i := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [h, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

variable [Algebra ℚ K]

/-- **Every symmetric polynomial is the restriction of an invariant one.** -/
theorem exists_mem_invariants_restrict_eq {p : MvPolynomial ι K} (hp : p.IsSymmetric) :
    ∃ q ∈ invariants ι K, restrict q = p := by
  set S := (invariants ι K).map (restrict (ι := ι) (K := K))
  change p ∈ S
  have hpsum : ∀ k, psum ι K k ∈ S := fun k =>
    ⟨_, trace_pow_mem_invariants k, restrict_trace_pow k⟩
  have hesymm : ∀ k, esymm ι K k ∈ S := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [esymm_zero]
        exact one_mem S
      have h : (algebraMap K (MvPolynomial ι K) (algebraMap ℚ K (1 / k))) *
          ((k : MvPolynomial ι K) * esymm ι K k) = esymm ι K k := by
        rw [← mul_assoc, ← map_natCast (algebraMap K (MvPolynomial ι K)), ← map_mul,
          ← map_natCast (algebraMap ℚ K), ← map_mul, one_div,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), map_one, map_one, one_mul]
      rw [← h, mul_esymm_eq_sum]
      refine S.mul_mem (S.algebraMap_mem _) (S.mul_mem (S.pow_mem (neg_mem (one_mem S)) _)
        (S.sum_mem fun x hx => S.mul_mem (S.mul_mem (S.pow_mem (neg_mem (one_mem S)) _)
          (ih _ (mem_filter.1 hx).2)) (hpsum _)))
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := ι) K (n := Fintype.card ι) le_rfl ⟨p, hp⟩
  have e : p = aeval (fun i : Fin (Fintype.card ι) => esymm ι K (i + 1)) q := by
    rw [← esymmAlgHom_apply, hq]
  rw [e]
  clear hq e
  induction q using MvPolynomial.induction_on with
  | C r => simpa using S.algebraMap_mem r
  | add q q' hq hq' =>
    rw [map_add]
    exact S.add_mem hq hq'
  | mul_X q i hq =>
    rw [map_mul, aeval_X]
    exact S.mul_mem hq (hesymm _)

/-- The invariant extension of a symmetric polynomial. -/
def extend (p : MvPolynomial ι K) (hp : p.IsSymmetric) : MvPolynomial (ι × ι) K :=
  (exists_mem_invariants_restrict_eq hp).choose

theorem extend_mem_invariants {p : MvPolynomial ι K} (hp : p.IsSymmetric) :
    extend p hp ∈ invariants ι K :=
  (exists_mem_invariants_restrict_eq hp).choose_spec.1

/-- The extension restricts to the polynomial. -/
theorem restrict_extend {p : MvPolynomial ι K} (hp : p.IsSymmetric) :
    restrict (extend p hp) = p :=
  (exists_mem_invariants_restrict_eq hp).choose_spec.2

/-- The extension is the only invariant polynomial with that restriction. -/
theorem eq_extend [IsDomain K] [CharZero K] {p : MvPolynomial ι K} (hp : p.IsSymmetric)
    {q : MvPolynomial (ι × ι) K} (hq : q ∈ invariants ι K) (h : restrict q = p) :
    q = extend p hp :=
  sub_eq_zero.1 (eq_zero_of_restrict_eq_zero (sub_mem hq (extend_mem_invariants hp))
    (by rw [map_sub, h, restrict_extend, sub_self]))

end MatrixInvariant

end
