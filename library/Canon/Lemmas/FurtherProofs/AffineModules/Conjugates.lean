/-
Conjugates of locally nilpotent elements by exponentials.
-/
import Canon.Lemmas.ConformalBlock.Integrable.LocalExp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Exponentials of locally nilpotent elements

If `f` acts locally nilpotently in a representation of a Lie algebra and `ad f` is locally
nilpotent, the exponential of `f` turns the action of `x` into that of `exp (ad f) x`.  So a
subspace spanned by elements that act locally nilpotently, stable under these exponentials, is
stable under `ad f`.

## Main results

* `LieAlgebra.expSum_rep_apply`: the exponential intertwines `x` with `exp (ad f) x`.
* `LieAlgebra.exists_pow_expSum_apply_eq_zero`: conjugates of locally nilpotent elements.
-/

noncomputable section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  (ρ : L →ₗ⁅k⁆ Module.End k V)

/-- The powers of `f` past an element `x`. -/
theorem pow_rep_apply (f x : L) (w : V) (n : ℕ) :
    (ρ f ^ n) (ρ x w) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • ρ ((LieAlgebra.ad k L f ^ ij.1) x) ((ρ f ^ ij.2) w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun i j => ρ ((LieAlgebra.ad k L f ^ i) x) ((ρ f ^ j) w)) n, pow_succ',
      Module.End.mul_apply, ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [map_nsmul, Nat.choose_symm_of_eq_add hij.symm, ← nsmul_add, pow_succ', pow_succ',
      Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply, rep_lie_apply]
    congr 1
    abel

variable [CharZero k]

/-- The exponential of a locally nilpotent `f` intertwines `x` with `exp (ad f) x`. -/
theorem expSum_rep_apply {f x : L} {r : ℕ} (hr : (LieAlgebra.ad k L f ^ r) x = 0) {w : V} {N : ℕ}
    (hw : (ρ f ^ N) w = 0) :
    expSum (ρ f) (ρ x w) = ρ (expSum (LieAlgebra.ad k L f) x) (expSum (ρ f) w) := by
  have hxw : (ρ f ^ (N + r)) (ρ x w) = 0 := by
    rw [pow_rep_apply]
    refine sum_eq_zero fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rcases le_or_gt r ij.1 with h | h
    · rw [pow_apply_eq_zero_of_le hr h, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [pow_apply_eq_zero_of_le hw (by omega), map_zero, smul_zero]
  let g : ℕ × ℕ → V := fun ij => ((ij.1.factorial : k)⁻¹ * (ij.2.factorial : k)⁻¹) •
    ρ ((LieAlgebra.ad k L f ^ ij.1) x) ((ρ f ^ ij.2) w)
  have hg : ∀ ij, ij ∉ range r ×ˢ range N → g ij = 0 := fun ij hij => by
    rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hij
    rcases hij with h | h
    · simp only [g, pow_apply_eq_zero_of_le hr h, map_zero, LinearMap.zero_apply, smul_zero]
    · simp only [g, pow_apply_eq_zero_of_le hw h, map_zero, smul_zero]
  calc expSum (ρ f) (ρ x w)
      = ∑ n ∈ range (N + r), ∑ ij ∈ antidiagonal n, g ij := by
        rw [expSum_eq_sum hxw]
        refine sum_congr rfl fun n _ => ?_
        rw [pow_rep_apply, smul_sum]
        refine sum_congr rfl fun ij hij => ?_
        rw [mem_antidiagonal] at hij
        subst hij
        rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
        congr 1
        have h1 := Nat.cast_ne_zero (R := k).2 (Nat.factorial_ne_zero ij.1)
        have h2 := Nat.cast_ne_zero (R := k).2 (Nat.factorial_ne_zero ij.2)
        have h3 := Nat.cast_ne_zero (R := k).2
          (Nat.choose_pos (Nat.le_add_left ij.2 ij.1)).ne'
        have h4 : ((ij.1 + ij.2).choose ij.2 : k) * ij.1.factorial * ij.2.factorial =
            (ij.1 + ij.2).factorial := by
          exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
        rw [Nat.choose_symm_add, ← h4]
        field_simp
    _ = ∑ ij ∈ range r ×ˢ range N, g ij := by
        rw [← sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => ij.1 + ij.2)
          (t := range (N + r)) fun ij hij => by
            rw [mem_product, mem_range, mem_range] at hij
            rw [mem_range]
            omega]
        refine sum_congr rfl fun n _ => (sum_subset (fun ij hij => ?_) fun ij hij hij' => ?_).symm
        · rw [mem_filter] at hij
          exact mem_antidiagonal.2 hij.2
        · exact hg ij fun h => hij' (mem_filter.2 ⟨h, mem_antidiagonal.1 hij⟩)
    _ = ρ (expSum (LieAlgebra.ad k L f) x) (expSum (ρ f) w) := by
        rw [expSum_eq_sum hr, map_sum, LinearMap.sum_apply, expSum_eq_sum hw, sum_product]
        refine sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact sum_congr rfl fun j _ => by
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

omit [CharZero k] in
/-- Exponentials of brackets and linear maps that respect the brackets. -/
theorem expSum_ad_map {g : Type*} [LieRing g] [LieAlgebra k g] (T : g →ₗ[k] L) {y x : g} {y' : L}
    (hT : ∀ x, ⁅y', T x⁆ = T ⁅y, x⁆) {r : ℕ} (hr : (LieAlgebra.ad k g y ^ r) x = 0) :
    (LieAlgebra.ad k L y' ^ r) (T x) = 0 ∧
      expSum (LieAlgebra.ad k L y') (T x) = T (expSum (LieAlgebra.ad k g y) x) := by
  have h : ∀ j, (LieAlgebra.ad k L y' ^ j) (T x) = T ((LieAlgebra.ad k g y ^ j) x) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact hT _
  have h0 : (LieAlgebra.ad k L y' ^ r) (T x) = 0 := by rw [h, hr, map_zero]
  refine ⟨h0, ?_⟩
  rw [expSum_eq_sum h0, expSum_eq_sum hr, map_sum]
  exact sum_congr rfl fun j _ => by rw [h, map_smul]

/-- The conjugate of a locally nilpotent element by a locally nilpotent one is locally
nilpotent. -/
theorem exists_pow_expSum_apply_eq_zero {f x : L} (hfx : ∃ r, (LieAlgebra.ad k L f ^ r) x = 0)
    (hf : ∀ w, ∃ n, (ρ f ^ n) w = 0) (hx : ∀ w, ∃ n, (ρ x ^ n) w = 0) (w : V) :
    ∃ n, (ρ (expSum (LieAlgebra.ad k L f) x) ^ n) w = 0 := by
  obtain ⟨r, hr⟩ := hfx
  obtain ⟨N, hN⟩ := hf w
  obtain ⟨u, -, -, rfl⟩ := exists_expSum_eq ρ w hN
  obtain ⟨n, hn⟩ := hx u
  refine ⟨n, ?_⟩
  have key : ∀ j, (ρ (expSum (LieAlgebra.ad k L f) x) ^ j) (expSum (ρ f) u) =
      expSum (ρ f) ((ρ x ^ j) u) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨N, hN⟩ := hf ((ρ x ^ j) u)
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
        expSum_rep_apply ρ hr hN]
  rw [key, hn, expSum_eq_sum (N := 0) (map_zero _), range_zero, sum_empty]

/-- A subspace that contains all conjugates of `x` by the multiples of `f` contains `⁅f, x⁆`. -/
theorem lie_mem_of_forall_expSum_mem {W : Submodule k L} {f x : L}
    (hfx : ∃ r, (LieAlgebra.ad k L f ^ r) x = 0)
    (h : ∀ s : k, expSum (LieAlgebra.ad k L (s • f)) x ∈ W) : ⁅f, x⁆ ∈ W := by
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨r, hr⟩ := hfx
  by_contra hW
  obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_le_ker_of_notMem hW
  let P : Polynomial k := ∑ i ∈ range (r + 2),
    Polynomial.monomial i ((i.factorial : k)⁻¹ * φ ((LieAlgebra.ad k L f ^ i) x))
  have hP : P = 0 := Polynomial.funext fun s => by
    have h1 : φ (expSum (LieAlgebra.ad k L (s • f)) x) = 0 := hφW (h s)
    have h2 : (LieAlgebra.ad k L (s • f) ^ (r + 2)) x = 0 := by
      rw [map_smul, smul_pow, LinearMap.smul_apply, pow_apply_eq_zero_of_le hr (by omega),
        smul_zero]
    rw [expSum_eq_sum h2, map_sum] at h1
    rw [Polynomial.eval_zero, ← h1, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, map_smul, map_smul, smul_pow, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have h1 := congrArg (fun p => Polynomial.coeff p 1) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
  rw [sum_ite_eq' (range (r + 2)) 1, if_pos (mem_range.2 (by omega))] at h1
  exact hφ (by simpa using h1)

end LieAlgebra

end
