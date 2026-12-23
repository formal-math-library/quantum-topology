/-
Degrees of irreducible projective representations of finite groups.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Degrees of irreducible projective representations of finite groups

Let `u` be a projective representation of a finite group `L` on a vector space `V` over an
algebraically closed field, `u l * u m = c l m • u (l * m)`.  If its matrix coefficients satisfy
Schur's relations with the factor `τ`, as those of an irreducible representation do for
`τ = |L| / dim V`, then `τ` is an algebraic integer (`isIntegral_of_schur`).  So the degree of an
irreducible projective representation divides the order of the group.
-/

namespace FurtherProofs.StrongFrobenius

open Module

universe w v

variable {k : Type w} [Field k] [IsAlgClosed k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The trace of an endomorphism with a power that is a root of unity is an algebraic integer. -/
theorem isIntegral_trace_of_pow_eq_smul {f : End k V} {n e : ℕ} (hn : 0 < n) (he : 0 < e) {a : k}
    (ha : a ^ e = 1) (hf : f ^ n = a • 1) : IsIntegral ℤ (LinearMap.trace k V f) := by
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun x hx => ?_
  have hx1 : f.HasEigenvalue x := (End.hasEigenvalue_iff_isRoot_charpoly f x).2
    (Polynomial.isRoot_of_mem_roots hx)
  obtain ⟨v, hv⟩ := hx1.exists_hasEigenvector
  have h1 : x ^ n = a := by
    have h2 : (f ^ n) v = x ^ n • v := hv.pow_apply n
    rw [hf] at h2
    exact (smul_left_injective k hv.2 (show a • v = x ^ n • v from h2)).symm
  exact IsIntegral.of_pow (Nat.mul_pos hn he) (by rw [pow_mul, h1, ha]; exact isIntegral_one)

variable {L : Type*} [Group L] {u u' : L → End k V} {c : L → L → k}

omit [IsAlgClosed k] [FiniteDimensional k V] in
/-- The powers of an operator of a projective representation are multiples of the operators of the
powers. -/
theorem exists_pow_eq_smul (hmul : ∀ l m, u l * u m = c l m • u (l * m)) (l : L) (n : ℕ) :
    ∃ a : k, u l ^ (n + 1) = a • u (l ^ (n + 1)) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a * c (l ^ (n + 1)) l, by
      rw [pow_succ, ha, smul_mul_assoc, hmul, smul_smul, ← pow_succ]⟩

variable [Fintype L] {ι : Type*} [Fintype ι] {b : Basis ι k V}

/-- The case of `isIntegral_of_schur` in which all operators have determinant `1`. -/
theorem isIntegral_of_schur_of_det_eq_one [Nontrivial V] (huu' : ∀ l, u l * u' l = 1)
    (hmul : ∀ l m, u l * u m = c l m • u (l * m)) (hdet : ∀ l, LinearMap.det (u l) = 1) {τ : k}
    (hτ : ∀ i v w, ∑ l, b.coord i (u' l v) • u l w = (τ * b.coord i w) • v) :
    IsIntegral ℤ τ := by
  have he : 0 < finrank k V := finrank_pos
  have hu'u : ∀ l, u' l * u l = 1 := fun l => mul_eq_one_comm.1 (huu' l)
  have hc : ∀ l m, c l m ^ finrank k V = 1 := fun l m => by
    have h := congrArg LinearMap.det (hmul l m)
    rw [map_mul, hdet, hdet, LinearMap.det_smul, hdet] at h
    simpa using h.symm
  have hdet' : ∀ l, LinearMap.det (u' l) = 1 := fun l => by
    have h := congrArg LinearMap.det (huu' l)
    rwa [map_mul, hdet, one_mul, map_one] at h
  -- the operator of the neutral element is a scalar, and so is a power of each operator
  have hone : u 1 = c 1 1 • 1 := by
    have h := congrArg (· * u' 1) (hmul 1 1)
    simpa only [mul_assoc, huu', mul_one, smul_mul_assoc] using h
  have htr : ∀ l, IsIntegral ℤ (LinearMap.trace k V (u' l)) := fun l => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := L))
    obtain ⟨a, ha⟩ := exists_pow_eq_smul hmul l n
    have h1 : u l ^ (n + 1) = (a * c 1 1) • 1 := by
      rw [ha, ← Nat.succ_eq_add_one, ← hn, pow_card_eq_one, hone, smul_smul]
    have h2 : (a * c 1 1) ^ finrank k V = 1 := by
      have h := congrArg LinearMap.det h1
      rw [map_pow, hdet, one_pow, LinearMap.det_smul, map_one, mul_one] at h
      exact h.symm
    have h3 : u' l ^ (n + 1) = (a * c 1 1)⁻¹ • 1 := by
      have hne : a * c 1 1 ≠ 0 := fun h0 => by
        rw [h0, zero_pow he.ne'] at h2
        exact zero_ne_one h2
      have hcomm : Commute (u l) (u' l) := (huu' l).trans (hu'u l).symm
      have h4 : u l ^ (n + 1) * u' l ^ (n + 1) = 1 := by
        rw [← hcomm.mul_pow, huu', one_pow]
      rw [h1, smul_mul_assoc, one_mul] at h4
      rw [← h4, smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact isIntegral_trace_of_pow_eq_smul n.succ_pos he (by rw [inv_pow, h2, inv_one]) h3
  -- Schur's relation for the traces
  have hz : ∑ l, LinearMap.trace k V (u' l) • u l = τ • 1 := by
    ext w
    have h2 : ∀ l, LinearMap.trace k V (u' l) = ∑ i, b.coord i (u' l (b i)) := fun l => by
      classical
      rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply]
    calc (∑ l, LinearMap.trace k V (u' l) • u l) w
        = ∑ i, ∑ l, b.coord i (u' l (b i)) • u l w := by
          rw [LinearMap.sum_apply, Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by
            rw [LinearMap.smul_apply, h2, Finset.sum_smul]
      _ = τ • ∑ i, b.coord i w • b i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hτ, mul_smul]
      _ = (τ • (1 : End k V)) w := by
          rw [LinearMap.smul_apply]
          exact congrArg _ (b.sum_repr w)
  -- the algebraic integers span a module over which `τ` acts
  let O := integralClosure ℤ k
  suffices h : IsIntegral O τ from isIntegral_trans (A := O) τ h
  let N : Submodule O (End k V) := Submodule.span O (Set.range u)
  have hmem : ∀ (a : k), IsIntegral ℤ a → ∀ x ∈ N, a • x ∈ N := fun a ha x hx =>
    N.smul_mem (⟨a, ha⟩ : O) hx
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range u)) τ
    fun x hx => ?_
  · intro h0
    have h1 : u 1 ∈ N := Submodule.subset_span ⟨1, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    have h2 := huu' 1
    rw [h1, zero_mul] at h2
    exact zero_ne_one h2
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have h1 : τ • u m = ∑ l, LinearMap.trace k V (u' l) • c l m • u (l * m) := by
        have h := congrArg (· * u m) hz
        simp only [Finset.sum_mul, smul_mul_assoc, one_mul, hmul] at h
        exact h.symm
      rw [h1]
      exact N.sum_mem fun l _ => hmem _ (htr l) _ (hmem _
        (IsIntegral.of_pow he (by rw [hc]; exact isIntegral_one)) _
        (Submodule.subset_span ⟨_, rfl⟩))
    | zero => rw [smul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact N.smul_mem a hx

/-- Let `u` be a projective representation of a finite group `L` on a vector space `V` over an
algebraically closed field whose matrix coefficients satisfy Schur's relations with the factor `τ`.
Then `τ` is an algebraic integer. -/
theorem isIntegral_of_schur [Nontrivial V] (huu' : ∀ l, u l * u' l = 1)
    (hmul : ∀ l m, u l * u m = c l m • u (l * m)) {τ : k}
    (hτ : ∀ i v w, ∑ l, b.coord i (u' l v) • u l w = (τ * b.coord i w) • v) :
    IsIntegral ℤ τ := by
  have he : 0 < finrank k V := finrank_pos
  have hdet : ∀ l, LinearMap.det (u l) ≠ 0 := fun l h0 => by
    have h := congrArg LinearMap.det (huu' l)
    rw [map_mul, h0, zero_mul, map_one] at h
    exact zero_ne_one h
  choose s hs using fun l => IsAlgClosed.exists_pow_nat_eq (LinearMap.det (u l))⁻¹ he
  have hs0 : ∀ l, s l ≠ 0 := fun l h0 => by
    have h := hs l
    rw [h0, zero_pow he.ne'] at h
    exact inv_ne_zero (hdet l) h.symm
  refine isIntegral_of_schur_of_det_eq_one (b := b) (u := fun l => s l • u l)
    (u' := fun l => (s l)⁻¹ • u' l) (c := fun l m => s l * s m * c l m * (s (l * m))⁻¹)
    (fun l => ?_) (fun l m => ?_) (fun l => ?_) fun i v w => ?_
  · rw [smul_mul_smul_comm, huu', mul_inv_cancel₀ (hs0 l), one_smul]
  · rw [smul_mul_smul_comm, hmul, smul_smul, smul_smul, inv_mul_cancel_right₀ (hs0 _)]
  · rw [LinearMap.det_smul, hs, inv_mul_cancel₀ (hdet l)]
  · rw [← hτ i v w]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, smul_eq_mul]
    congr 1
    field_simp [hs0 l]

end FurtherProofs.StrongFrobenius
