/-
Small eigenvalues of integral matrices.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small eigenvalues of integral matrices

The product of the non-zero eigenvalues of a symmetric integral matrix is an integer different
from zero.  So, if the eigenvalues lie between zero and a constant, few of them are small and not
zero, and "few" does not depend on the matrix.

## Main results

* `Canon.ProfiniteBoundary.one_le_prod_abs_eigenvalues`: the product of the non-zero eigenvalues;
* `Canon.ProfiniteBoundary.exists_sum_eigenvalues_pow_le`: small eigenvalues are rare.
-/

open Polynomial Matrix

namespace Canon.ProfiniteBoundary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trailing coefficient of a product. -/
theorem trailingCoeff_prod {ι R : Type*} [CommRing R] [IsDomain R] (s : Finset ι) (p : ι → R[X]) :
    (∏ i ∈ s, p i).trailingCoeff = ∏ i ∈ s, (p i).trailingCoeff :=
  map_prod ({ toFun := trailingCoeff, map_one' := by simp [trailingCoeff],
              map_mul' := trailingCoeff_mul } : R[X] →* R) p s

/-- An injective homomorphism keeps the trailing coefficient. -/
theorem trailingCoeff_map {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).trailingCoeff = f p.trailingCoeff := by
  have : (p.map f).natTrailingDegree = p.natTrailingDegree := by
    rw [natTrailingDegree, natTrailingDegree, trailingDegree, trailingDegree,
      support_map_of_injective p hf]
  rw [trailingCoeff, this, coeff_map, trailingCoeff]

/-- The trailing coefficient of a linear factor. -/
theorem trailingCoeff_X_sub_C (a : ℝ) :
    (X - C a : ℝ[X]).trailingCoeff = if a = 0 then 1 else -a := by
  split_ifs with h
  · simp [h, trailingCoeff]
  · rw [trailingCoeff_eq_coeff_zero] <;> simp [h]

/-- The product of the non-zero eigenvalues of an integral matrix is at least one. -/
theorem one_le_prod_abs_eigenvalues (A : Matrix n n ℤ)
    (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian) :
    1 ≤ ∏ i, if hA.eigenvalues i = 0 then 1 else |hA.eigenvalues i| := by
  have hmap : (A.charpoly).map (Int.castRingHom ℝ) = ∏ i, (X - C (hA.eigenvalues i)) := by
    rw [← Matrix.charpoly_map]
    exact hA.charpoly_eq
  have ht : ((A.charpoly.trailingCoeff : ℤ) : ℝ) =
      ∏ i, (X - C (hA.eigenvalues i)).trailingCoeff := by
    rw [← trailingCoeff_prod, ← hmap, trailingCoeff_map Int.cast_injective, Int.coe_castRingHom]
  calc (1 : ℝ) ≤ |((A.charpoly.trailingCoeff : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs
          (trailingCoeff_nonzero_iff_nonzero.2 (Matrix.charpoly_monic A).ne_zero)
    _ = _ := by
        rw [ht, Finset.abs_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [trailingCoeff_X_sub_C]
        split_ifs <;> simp

/-- A power of `1 - t` is small unless `t` is, and then its logarithm is large. -/
theorem one_sub_pow_le {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t ≤ 1) (q : ℕ) :
    (1 - t) ^ q ≤ Real.log t⁻¹ / Real.log s⁻¹ + (1 - s) ^ q := by
  have hls : 0 < Real.log s⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hs, hs1⟩)
  have hlt : 0 ≤ Real.log t⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨ht, ht1⟩)
  rcases le_total t s with h | h
  · have h1 : 1 ≤ Real.log t⁻¹ / Real.log s⁻¹ :=
      (one_le_div hls).2 (Real.log_le_log (inv_pos.2 hs) (inv_anti₀ ht h))
    have h2 : (1 - t) ^ q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - s) ^ q := pow_nonneg (by linarith) q
    linarith
  · have h1 : (1 - t) ^ q ≤ (1 - s) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
    have h2 : 0 ≤ Real.log t⁻¹ / Real.log s⁻¹ := div_nonneg hlt hls.le
    linarith

open Filter Topology in
/-- **Small eigenvalues of integral matrices are rare**, uniformly in the size of the matrix. -/
theorem exists_sum_eigenvalues_pow_le {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
      (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian),
      (∀ i, 0 ≤ hA.eigenvalues i) → (∀ i, hA.eigenvalues i ≤ K) →
      ∑ i, (if hA.eigenvalues i = 0 then 0 else (1 - hA.eigenvalues i / K) ^ q) ≤
        ε * Fintype.card n := by
  have hK0 : 0 < K := one_pos.trans_le hK
  -- the threshold
  obtain ⟨s, hs, hs1, hsK⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Real.log K / Real.log s⁻¹ ≤ ε / 2 := by
    have h : Tendsto (fun s : ℝ => Real.log K / Real.log s⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    obtain ⟨s, h1, h2, h3⟩ := ((h.eventually (ge_mem_nhds (half_pos hε))).and
      (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨s, h2, h3, h1⟩
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 - s by linarith) (by linarith)).eventually (ge_mem_nhds (half_pos hε)))
  refine ⟨q₀, fun q hq n _ _ A hA h0 h1 => ?_⟩
  have hls : 0 < Real.log s⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hs, hs1⟩)
  have key : ∀ i, (if hA.eigenvalues i = 0 then 0 else (1 - hA.eigenvalues i / K) ^ q) ≤
      (Real.log K - Real.log (if hA.eigenvalues i = 0 then 1 else |hA.eigenvalues i|)) /
        Real.log s⁻¹ + ε / 2 := fun i => by
    split_ifs with h
    · rw [Real.log_one, sub_zero]
      have := div_nonneg (Real.log_nonneg hK) hls.le
      linarith
    · have hpos := (h0 i).lt_of_ne' h
      refine (one_sub_pow_le hs hs1 (div_pos hpos hK0) ((div_le_one hK0).2 (h1 i)) q).trans ?_
      rw [inv_div, Real.log_div hK0.ne' h, abs_of_pos hpos]
      gcongr
      exact hq₀ q hq
  calc _ ≤ ∑ i, ((Real.log K - Real.log (if hA.eigenvalues i = 0 then 1 else |hA.eigenvalues i|)) /
        Real.log s⁻¹ + ε / 2) := Finset.sum_le_sum fun i _ => key i
    _ = Fintype.card n * (Real.log K / Real.log s⁻¹) -
        Real.log (∏ i, if hA.eigenvalues i = 0 then 1 else |hA.eigenvalues i|) / Real.log s⁻¹ +
          Fintype.card n * (ε / 2) := by
        rw [Real.log_prod]
        · simp only [sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, Finset.sum_div]
        · intro i _
          split_ifs with h
          exacts [one_ne_zero, abs_ne_zero.2 h]
    _ ≤ Fintype.card n * (ε / 2) - 0 + Fintype.card n * (ε / 2) := by
        gcongr
        exact div_nonneg (Real.log_nonneg (one_le_prod_abs_eigenvalues A hA)) hls.le
    _ = ε * Fintype.card n := by ring

end Canon.ProfiniteBoundary
