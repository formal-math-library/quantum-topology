import Canon.GukovManolescu.QSeries
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

/-!
# Expansions with integer and half-odd powers

The series of a plumbed knot with several nodes has at `q = e^h`, `h = -s²`, an expansion in powers
of `s`, in which the even powers, that is the integer powers of `h`, are what the source prescribes.
Here the even part is shown to be determined by the series, and the expansions without odd part are
identified with the expansions in powers of `h`.

## Main results

* `FurtherNotions.GukovManolescu.evenPart_unique`
* `FurtherNotions.GukovManolescu.hasExpExpansion_iff_isBigO`
-/

open Filter Asymptotics GukovManolescu
open scoped Topology

namespace FurtherNotions.GukovManolescu

/-- A polynomial that is `O(s^K)` as `s → 0` from above has no coefficient below `K`. -/
theorem coeff_eq_zero_of_isBigO {p : Polynomial ℝ} {K : ℕ}
    (h : (fun s : ℝ => p.eval s) =O[𝓝[>] 0] fun s => s ^ K) {i : ℕ} (hi : i < K) :
    p.coeff i = 0 := by
  by_contra hpi
  have hp : p ≠ 0 := fun h0 => hpi (by rw [h0, Polynomial.coeff_zero])
  obtain ⟨q, hq, hdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  set m := p.rootMultiplicity 0
  rw [Polynomial.C_0, sub_zero] at hq hdvd
  have hmi : m ≤ i := by
    by_contra hlt
    exact hpi (Polynomial.X_pow_dvd_iff.1 ⟨q, hq⟩ i (not_le.1 hlt))
  have h1 : (fun s : ℝ => q.eval s) =O[𝓝[>] 0] fun s => s ^ (K - m) := by
    have h2 := h.mul (isBigO_refl (fun s : ℝ => (s ^ m)⁻¹) (𝓝[>] 0))
    refine h2.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [pow_sub₀ _ hs.ne' (by omega)]
  have h3 : Tendsto (fun s : ℝ => s ^ (K - m)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow (K - m)).tendsto' 0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds
  have h4 : q.eval 0 = 0 :=
    tendsto_nhds_unique ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (h1.trans_tendsto h3)
  exact hdvd (Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero]))

/-- **The even part of an expansion is unique.**  If a series has at `q = e^{-s²}` an expansion with
even part `∑ a_j (-s²)^j` and finitely many negative odd powers of `s`, the `a_j` are determined. -/
theorem evenPart_unique {φ : HahnSeries ℚ ℚ} {a a' b b' : ℕ → ℝ} {l l' : ℕ}
    (h : ∀ n : ℕ, (fun s : ℝ => evalExp φ (-s ^ 2) - ∑ j ∈ Finset.range n, a j * (-s ^ 2) ^ j -
      ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n))
    (h' : ∀ n : ℕ, (fun s : ℝ => evalExp φ (-s ^ 2) - ∑ j ∈ Finset.range n, a' j * (-s ^ 2) ^ j -
      ∑ j ∈ Finset.range (n + l'), b' j * s ^ (2 * (j - l' : ℤ) + 1))
        =O[𝓝[>] 0] fun s => s ^ (2 * n)) : a = a' := by
  funext i
  set L := l + l'
  let P : Polynomial ℝ :=
    ∑ j ∈ Finset.range (i + 1),
        Polynomial.C ((a' j - a j) * (-1) ^ j) * Polynomial.X ^ (2 * (j + L)) +
      ∑ j ∈ Finset.range (i + 1 + l'), Polynomial.C (b' j) * Polynomial.X ^ (2 * (j + l) + 1) -
        ∑ j ∈ Finset.range (i + 1 + l), Polynomial.C (b j) * Polynomial.X ^ (2 * (j + l') + 1)
  have hP : (fun s : ℝ => P.eval s) =O[𝓝[>] 0] fun s => s ^ (2 * (i + 1 + L)) := by
    have h1 := ((h (i + 1)).sub (h' (i + 1))).mul
      (isBigO_refl (fun s : ℝ => s ^ (2 * L)) (𝓝[>] 0))
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h2 : ∀ j k m : ℕ,
          s ^ (2 * (j - k : ℤ) + 1) * s ^ (2 * (k + m)) = s ^ (2 * (j + m) + 1) := fun j k m => by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hs.ne']
          congr 1
          push_cast
          ring
      have h3 : ∀ j : ℕ, (-s ^ 2) ^ j * s ^ (2 * L) = (-1) ^ j * s ^ (2 * (j + L)) := fun j => by
        rw [neg_pow, ← pow_mul]
        ring
      simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have e1 : ∀ (c : ℕ → ℝ) (n : ℕ), (∑ j ∈ Finset.range n, c j * (-s ^ 2) ^ j) * s ^ (2 * L) =
          ∑ j ∈ Finset.range n, c j * (-1) ^ j * s ^ (2 * (j + L)) := fun c n => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, h3, ← mul_assoc]
      have e2 : ∀ (c : ℕ → ℝ) (n k m : ℕ),
          (∑ j ∈ Finset.range n, c j * s ^ (2 * (j - k : ℤ) + 1)) * s ^ (2 * (k + m)) =
            ∑ j ∈ Finset.range n, c j * s ^ (2 * (j + m) + 1) := fun c n k m => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, h2]
      have e3 := e2 b' (i + 1 + l') l' l
      rw [add_comm l' l] at e3
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [e1, e1, e2, e3]
      ring
    · exact .of_eq (funext fun s => by rw [← pow_add, ← mul_add])
  have h0 := coeff_eq_zero_of_isBigO hP (i := 2 * (i + L)) (by omega)
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h0
  rw [Finset.sum_eq_single i, Finset.sum_eq_zero, Finset.sum_eq_zero] at h0
  · simp only [if_true, mul_one, add_zero, sub_zero] at h0
    have := (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ (by norm_num))
    linarith
  · intro j _
    rw [if_neg (by omega), mul_zero]
  · intro j _
    rw [if_neg (by omega), mul_zero]
  · intro j _ hj
    rw [if_neg (by omega), mul_zero]
  · intro hi
    simp at hi

/-- As `s → 0` from above, `-s²` tends to `0` from below. -/
theorem tendsto_neg_sq : Tendsto (fun s : ℝ => -s ^ 2) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact neg_lt_zero.2 (pow_pos hs 2)

/-- As `h → 0` from below, `√(-h)` tends to `0` from above. -/
theorem tendsto_sqrt_neg : Tendsto (fun h : ℝ => √(-h)) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    exact Real.sqrt_pos.2 (neg_pos.2 hh)

/-- **Without odd powers of `s` the expansion is the one in powers of `h`.**  A series that
converges at `q = e^h` for small `h < 0` has the expansion `∑ a_j h^j` if and only if it has at
`q = e^{-s²}` the expansion with even part `∑ a_j (-s²)^j` and odd part `0`. -/
theorem hasExpExpansion_iff_isBigO {φ : HahnSeries ℚ ℚ} {a : ℕ → ℝ} (l : ℕ)
    (hφ : ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (φ.coeff e : ℝ) * Real.exp ((e : ℝ) * h)) :
    HasExpExpansion φ a ↔ ∀ n : ℕ, (fun s : ℝ => evalExp φ (-s ^ 2) -
      ∑ j ∈ Finset.range n, a j * (-s ^ 2) ^ j -
        ∑ j ∈ Finset.range (n + l), (0 : ℕ → ℝ) j * s ^ (2 * (j - l : ℤ) + 1))
          =O[𝓝[>] 0] fun s => s ^ (2 * n) := by
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  refine ⟨fun h n => ((h.2 n).comp_tendsto tendsto_neg_sq).trans ?_, fun h => ⟨hφ, fun n =>
    (((h n).comp_tendsto tendsto_sqrt_neg).congr' ?_ .rfl).trans ?_⟩⟩
  · refine .of_bound 1 (.of_forall fun s => ?_)
    simp [pow_mul]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp only [Function.comp_apply]
    rw [Real.sq_sqrt (neg_pos.2 ht).le, neg_neg]
  · refine .of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp only [Function.comp_apply]
    rw [pow_mul, Real.sq_sqrt (neg_pos.2 ht).le, one_mul, norm_pow, norm_neg, norm_pow]

end FurtherNotions.GukovManolescu
